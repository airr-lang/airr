//! A shared plan contains only positions in immutable input syntax. Each
//! instantiation allocates fresh result slots and visits every constant.
use super::*;
use std::sync::Arc;

pub(super) struct Step {
    pub id: ExprId,
    // Same order as Expr::children. Let has the largest arity (three).
    pub children: [usize; 3],
}

#[derive(Default)]
pub(super) struct Plans {
    slots: Vec<Option<Arc<[Step]>>>,
    steps: usize,
}

impl Plans {
    pub fn bytes(&self) -> usize {
        self.slots.capacity() * size_of::<Option<Arc<[Step]>>>() + self.steps * size_of::<Step>()
    }

    pub fn get(&mut self, src: &Pending, root: ExprId, cache: bool) -> Arc<[Step]> {
        // Bound both the number of roots and the size of one retained plan.
        // On collision compare the exact input root before using any slot.
        let slot = root.0 % 4096;
        if cache
            && let Some(Some(plan)) = self.slots.get(slot)
            && plan.last().unwrap().id == root
        {
            return plan.clone();
        }
        let mut positions = HashMap::new();
        let mut stack = vec![root];
        let mut order = Vec::new();
        while let Some(id) = stack.pop() {
            if positions.insert(id, 0).is_none() {
                order.push(id);
                stack.extend(src.expr(id).children());
            }
        }
        // Internal IDs, unlike external numbers, always follow their children.
        order.sort_unstable_by_key(|id| id.0);
        let plan: Arc<[Step]> = order
            .into_iter()
            .enumerate()
            .map(|(i, id)| {
                let mut children = [0; 3];
                for (dst, child) in children.iter_mut().zip(src.expr(id).children()) {
                    *dst = positions[&child];
                }
                positions.insert(id, i);
                Step { id, children }
            })
            .collect();
        if cache && plan.len() <= 256 {
            if self.slots.is_empty() {
                self.slots.resize(4096, None);
            }
            if let Some(old) = self.slots[slot].replace(plan.clone()) {
                self.steps -= old.len();
            }
            self.steps += plan.len();
        }
        plan
    }
}

// Names belong to a single immutable export. Keep the first label per
// slot and undo just the insertions made in a discarded arena suffix.
#[derive(Default)]
pub(super) struct BinderLabels {
    slots: Vec<Option<(NameId, usize)>>,
    order: Vec<usize>,
}

impl BinderLabels {
    pub fn bytes(&self) -> usize {
        self.slots.capacity() * size_of::<Option<(NameId, usize)>>()
            + self.order.capacity() * size_of::<usize>()
    }

    pub fn get(&mut self, src: &Pending, name: NameId, labels: &mut Vec<String>) -> i64 {
        if self.slots.is_empty() {
            self.slots.resize(4096, None);
        }
        let slot = name.0 % self.slots.len();
        let index = labels.len();
        match self.slots[slot] {
            Some((prior, id)) if prior == name => return id as i64,
            None => {
                self.slots[slot] = Some((name, index));
                self.order.push(slot);
            }
            _ => {}
        }
        labels.push(src.display_name(name));
        index as i64
    }

    pub fn truncate(&mut self, len: usize) {
        while let Some(&slot) = self.order.last() {
            if self.slots[slot].unwrap().1 < len {
                break;
            }
            self.order.pop();
            self.slots[slot] = None;
        }
    }
}
