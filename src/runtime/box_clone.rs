use super::{collections::Heap, owners::Owners};
use crate::value::{CloneOp, RecordType, Ty, Value, Values};

enum Task {
    Visit(Value),
    Box(RecordType),
    Assemble(Value, usize),
}

struct Job {
    scope: usize,
    leaves: Vec<Ty>,
    tasks: Vec<Task>,
    values: Vec<Value>,
    input: Option<Value>,
}

impl Job {
    /// Walk derived fields in declaration order. A user-written Clone pauses
    /// the traversal and runs as an ordinary compiled method in the caller.
    fn advance(&mut self, owners: &mut Owners) -> Result<u64, String> {
        while let Some(task) = self.tasks.pop() {
            match task {
                Task::Visit(value) => {
                    if let Some(tag) = self.leaves.iter().position(|ty| *ty == value.ty()) {
                        self.input = Some(value);
                        return Ok(tag as u64);
                    }
                    match value {
                        Value::Struct(s, v) if s.is_box() => {
                            let Value::I64(id) = v.0[0] else {
                                unreachable!("box layout")
                            };
                            self.tasks.push(Task::Box(s));
                            self.tasks
                                .push(Task::Visit(owners.read_box(id as u64)?.clone()));
                        }
                        mut value @ (Value::Variant(..) | Value::Struct(..)) => {
                            let (Value::Variant(_, _, items) | Value::Struct(_, items)) =
                                &mut value
                            else {
                                unreachable!()
                            };
                            let fields = std::mem::take(&mut items.0);
                            self.tasks.push(Task::Assemble(value, fields.len()));
                            self.tasks.extend(fields.into_iter().rev().map(Task::Visit));
                        }
                        value => self.values.push(value),
                    }
                }
                Task::Assemble(mut value, count) => {
                    let (Value::Variant(_, _, fields) | Value::Struct(_, fields)) = &mut value
                    else {
                        unreachable!()
                    };
                    fields.0 = self.values.split_off(self.values.len() - count);
                    self.values.push(value);
                }
                Task::Box(s) => {
                    let owner =
                        owners.new_box(self.scope, self.values.pop().expect("cloned payload"));
                    self.values
                        .push(Value::Struct(s, Values(vec![Value::I64(owner as i64)])));
                }
            }
        }
        Ok(u64::MAX)
    }
}

#[derive(Default)]
pub(super) struct Jobs(Vec<Job>);

impl Jobs {
    pub fn run(
        &mut self,
        op: &CloneOp,
        ty: &Ty,
        args: &[u64],
        heap: &mut Heap,
        owners: &mut Owners,
    ) -> Result<u64, String> {
        if let CloneOp::Start(scope, leaves) = op {
            let root = heap.decode(ty, args[0]).ok_or("invalid box")?;
            let id = self.0.len();
            self.0.push(Job {
                scope: *scope,
                leaves: leaves.0.arguments.clone(),
                tasks: vec![Task::Visit(root)],
                values: vec![],
                input: None,
            });
            return Ok(id as u64);
        }
        let id = args[0] as usize;
        let job = &mut self.0[id];
        match op {
            CloneOp::Step => job.advance(owners),
            CloneOp::Input(_) => Ok(heap.encode(job.input.as_ref().expect("pending Clone"))),
            CloneOp::Accept => {
                job.input.take();
                job.values
                    .push(heap.decode(ty, args[1]).ok_or("invalid Clone return")?);
                Ok(0)
            }
            CloneOp::Finish(_) => {
                debug_assert_eq!(id + 1, self.0.len());
                let mut job = self.0.pop().expect("active clone");
                Ok(heap.encode(&job.values.pop().expect("complete clone")))
            }
            CloneOp::Start(..) => unreachable!(),
        }
    }
}
