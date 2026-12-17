use super::{
    Frame,
    owners::Owners,
    workers::{self, Handle},
};
use crate::{
    diagnostic::Diagnostic,
    value::{RegionStep, RegionWrite, Ty, Value},
};
use std::{collections::HashMap, ops::Range};

enum Part {
    Boxed,
    Field(usize),
    Element(usize),
    Range(Range<usize>),
}
struct Write {
    root: String,
    path: Vec<Part>,
}

struct Task {
    handle: Option<Handle>,
    writes: Vec<Write>,
    changes: Vec<(Write, Value)>,
    result: Option<Result<(Value, Owners), Diagnostic>>,
}

impl Task {
    fn wait(&mut self) {
        let Some(handle) = self.handle.take() else {
            return;
        };
        self.result = Some(workers::join(handle).and_then(|(value, owners)| {
            if self.writes.is_empty() {
                return Ok((value, owners));
            }
            let Value::Struct(_, fields) = value else {
                return Err(Diagnostic::compiler("invalid scoped result"));
            };
            let mut fields = fields.0.into_iter();
            let result = fields
                .next()
                .ok_or_else(|| Diagnostic::compiler("empty scoped result"))?;
            self.changes.extend(self.writes.drain(..).zip(fields));
            Ok((result, owners))
        }));
    }
}

#[derive(Default)]
pub(super) struct Group {
    tasks: Vec<Task>,
}

impl Drop for Group {
    fn drop(&mut self) {
        // A native error can leave any instruction in the scope before its
        // normal barrier. Wait here while worker captures and code still live.
        for t in &mut self.tasks {
            t.wait();
        }
    }
}

#[derive(Default)]
pub(super) struct Scopes {
    next: u64,
    groups: HashMap<u64, Group>,
}

impl Scopes {
    pub fn begin(&mut self) -> u64 {
        let id = self.next;
        self.next += 1;
        self.groups.insert(id, Group::default());
        id
    }
    pub fn end(&mut self, id: u64) {
        self.groups.remove(&id);
    }
    pub fn wait(&mut self, id: u64) -> Result<(), Diagnostic> {
        let group = self
            .groups
            .get_mut(&id)
            .ok_or_else(|| Diagnostic::compiler("expired thread scope"))?;
        let mut error = None;
        for task in &mut group.tasks {
            task.wait();
            if let Some(Err(e)) = &task.result {
                error.get_or_insert_with(|| e.clone());
            }
        }
        error.map_or(Ok(()), Err)
    }
    pub fn join(&mut self, id: u64, index: usize) -> Result<(Value, Owners), Diagnostic> {
        let task = self
            .groups
            .get_mut(&id)
            .and_then(|g| g.tasks.get_mut(index))
            .ok_or_else(|| Diagnostic::compiler("expired scoped thread"))?;
        task.wait();
        task.result
            .take()
            .ok_or_else(|| Diagnostic::compiler("scoped handle already joined"))?
    }
    pub fn merge(
        &mut self,
        owners: &mut Owners,
        id: u64,
        root: &str,
        mut value: Value,
    ) -> Result<Value, String> {
        let group = self.groups.get_mut(&id).ok_or("expired scope")?;
        for task in &mut group.tasks {
            for (write, v) in &task.changes {
                if write.root == root {
                    replace(owners, &mut value, &write.path, v)?;
                }
            }
        }
        Ok(value)
    }
}

fn replace(
    owners: &mut Owners,
    target: &mut Value,
    path: &[Part],
    value: &Value,
) -> Result<(), String> {
    let Some((head, tail)) = path.split_first() else {
        *target = value.clone();
        return Ok(());
    };
    if let Part::Boxed = head {
        let Value::Struct(s, fields) = target else {
            return Err("invalid box".into());
        };
        let [Value::I64(id)] = &fields.0[..] else {
            return Err("invalid box owner".into());
        };
        if !s.is_box() {
            return Err("expected box".into());
        }
        let id = *id as u64;
        let mut inner = owners.read_box(id)?.clone();
        replace(owners, &mut inner, tail, value)?;
        return owners.write_box(id, inner);
    }
    let fields = match target {
        Value::Struct(_, fields) | Value::Vector(_, fields) => &mut fields.0,
        _ => return Err("invalid scoped storage".into()),
    };
    match head {
        Part::Boxed => unreachable!(),
        Part::Field(i) | Part::Element(i) => replace(
            owners,
            fields.get_mut(*i).ok_or("scoped index outside storage")?,
            tail,
            value,
        ),
        Part::Range(r) => {
            let dest = fields
                .get_mut(r.clone())
                .ok_or("scoped range outside storage")?;
            replace_slice(owners, dest, tail, value)?;
            Ok(())
        }
    }
}

fn replace_slice(
    owners: &mut Owners,
    slice: &mut [Value],
    path: &[Part],
    value: &Value,
) -> Result<(), String> {
    match path.split_first() {
        None => {
            let Value::Vector(_, values) = value else {
                return Err("scoped range requires a vector".into());
            };
            if slice.len() != values.0.len() {
                return Err("scoped range replacement must preserve its length".into());
            }
            slice.clone_from_slice(&values.0);
            Ok(())
        }
        Some((Part::Range(r), tail)) => replace_slice(
            owners,
            slice
                .get_mut(r.clone())
                .ok_or("scoped range outside storage")?,
            tail,
            value,
        ),
        Some((Part::Element(i), tail)) => replace(
            owners,
            slice.get_mut(*i).ok_or("scoped index outside storage")?,
            tail,
            value,
        ),
        _ => Err("invalid scoped slice projection".into()),
    }
}

pub(super) fn spawn(
    frame: &mut Frame<'_>,
    index: usize,
    count: usize,
    writes: Vec<RegionWrite>,
    types: &[Ty],
    args: &[u64],
) -> Result<u64, String> {
    let id = frame.data.heap.box_owner(args[0]);
    let mut offsets = args[count + 2..].iter().map(|&v| v as usize);
    let writes = writes
        .into_iter()
        .map(|w| Write {
            root: w.root,
            path: w
                .path
                .into_iter()
                .map(|p| match p {
                    RegionStep::Boxed => Part::Boxed,
                    RegionStep::Field(i) => Part::Field(i),
                    RegionStep::Element => Part::Element(offsets.next().expect("checked element")),
                    RegionStep::Range => Part::Range(
                        offsets.next().expect("checked range")
                            ..offsets.next().expect("checked range"),
                    ),
                })
                .collect(),
        })
        .collect();
    let handle = workers::spawn(frame, index, &types[1..count + 2], &args[1..count + 2])?;
    let tasks = &mut frame
        .scopes
        .groups
        .get_mut(&id)
        .ok_or("expired thread scope")?
        .tasks;
    let slot = tasks.len();
    tasks.push(Task {
        handle: Some(handle),
        writes,
        changes: vec![],
        result: None,
    });
    Ok(frame.data.heap.words(vec![id, slot as u64]))
}
