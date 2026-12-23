//! Relative effort is planning metadata. It has no effect on a contract,
//! resource limit or proof. An absent estimate is never a zero-point task.
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Serialize)]
pub(crate) struct Item<'a> {
    pub name: &'a str,
    pub group: Option<&'a str>,
    pub work: Option<u32>,
    pub pending: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub task_id: Option<&'a str>,
}

#[derive(Default, Serialize)]
struct Count {
    tasks: usize,
    points: u64,
    unestimated: usize,
}

impl Count {
    fn add(&mut self, work: Option<u32>) {
        self.tasks += 1;
        if let Some(n) = work {
            self.points += u64::from(n);
        } else {
            self.unestimated += 1;
        }
    }
}

#[derive(Default, Serialize)]
struct Load {
    total: Count,
    pending: Count,
}

impl Load {
    fn add(&mut self, item: &Item<'_>) {
        self.total.add(item.work);
        if item.pending {
            self.pending.add(item.work);
        }
    }
}

pub(crate) fn report<'a>(items: impl Iterator<Item = Item<'a>>) -> serde_json::Value {
    let mut load = Load::default();
    let mut groups = BTreeMap::<_, Load>::new();
    let mut tasks = Vec::new();
    for item in items {
        load.add(&item);
        if let Some(group) = item.group {
            groups.entry(group).or_default().add(&item);
        }
        tasks.push(item);
    }
    // A standalone AirR file carries no seat assignments.
    let pending_groups = tasks
        .iter()
        .all(|t| !t.pending || t.group.is_some())
        .then(|| groups.values().filter(|g| g.pending.tasks > 0).count());
    serde_json::json!({"total":load.total, "pending":load.pending, "pending_groups":pending_groups,
        "groups":groups, "tasks":tasks})
}
