//! Translate only the five private operations in the bundled queue module.
//! AirR checks ownership. Inlined borrows operate on the original queue.
use super::*;
use crate::{parser::Expr, value::RecordType};

const MODULE: &str = "std/src/compat.airr::queues";

pub(super) fn is_queue(s: &RecordType) -> bool {
    s.0.module == MODULE && matches!(s.0.name.as_str(), "Deque" | "PriorityQueue")
}

// Collapse the private state field and reborrows to their owning slot.
// Each queue has one owner even when a method is inlined inside a loop.
pub(super) fn owners(p: &Checked) -> Vec<usize> {
    let mut owners: Vec<_> = (0..p.steps.len()).collect();
    for (id, step) in p.steps.iter().enumerate() {
        let input = match &step.instruction {
            Instruction::Alias(input) => *input,
            Instruction::Apply(Operator::Field(_), args) => args[0],
            _ => continue,
        };
        let owner = owners[input];
        if matches!(&p.steps[owner].ty, Ty::Struct(s) if is_queue(s)) {
            owners[id] = owner;
        }
    }
    owners
}

const DEQUE: &str = r#"template<class T> struct AirrDeque {
    std::deque<T> values;
    AirrDeque() = default;
    explicit AirrDeque(const std::vector<T>& input) {
        for (T x : input) values.push_back(x);
    }
    void push(T x, bool front) {
        if (front) values.push_front(x);
        else values.push_back(x);
    }
    std::optional<T> read(bool front, bool remove) {
        if (values.empty()) return {};
        T x = front ? values.front() : values.back();
        if (remove) {
            if (front) values.pop_front();
            else values.pop_back();
        }
        return x;
    }
};"#;

const HEAP: &str = r#"template<class T> struct AirrPriorityQueue {
    std::priority_queue<T, std::deque<T>> values;
    AirrPriorityQueue() = default;
    explicit AirrPriorityQueue(const std::vector<T>& input) {
        for (T x : input) values.push(x);
    }
    void push(T x, bool) { values.push(x); }
    std::optional<T> read(bool, bool remove) {
        if (values.empty()) return {};
        T x = values.top();
        if (remove) values.pop();
        return x;
    }
};"#;

impl Emitter {
    pub(super) fn queue_type(&mut self, heap: bool, item: &Ty) -> Result<String, String> {
        // A deque also avoids vector<bool> proxy references in the heap.
        self.includes.extend(["deque", "vector", "optional"]);
        let name = if heap {
            self.includes.insert("queue");
            self.helpers.insert(HEAP);
            "AirrPriorityQueue"
        } else {
            self.helpers.insert(DEQUE);
            "AirrDeque"
        };
        Ok(format!("{name}<{}>", self.ty(item)?))
    }

    pub(super) fn queue_call(
        &mut self,
        project: &Project<'_>,
        program: &Checked,
        step: &Step,
        names: &[String],
        pad: &str,
    ) -> Result<String, String> {
        let Instruction::RustCall(call, ids) = &step.instruction else {
            unreachable!()
        };
        // Identify the original declaration, never match text inside a Rust block.
        let module = project
            .modules
            .iter()
            .find(|m| m.identity == MODULE && std::rc::Rc::ptr_eq(&m.source, &step.source))
            .ok_or("Rust calls")?;
        let function = module
            .file
            .functions
            .iter()
            .find(|f| {
                matches!(&f.body[..], [stmt] if matches!(&stmt.expression[..],
                [(Expr::RustBlock { .. }, pos)] if *pos == step.pos))
            })
            .ok_or("Rust calls")?;
        let sig = call
            .signature
            .as_ref()
            .map_err(|_| "invalid queue signature")?;
        // Captures are ordered by name, independently of parameter order.
        let input = |key: &str| {
            sig.inputs
                .iter()
                .zip(ids)
                .find_map(|((name, _), &i)| (name == key).then_some(i))
                .ok_or("missing queue operand")
        };
        let arg = |key| input(key).map(|id| names[id].as_str());
        Ok(match function.name {
            "new_deque" | "new_heap" => {
                let values = input("values")?;
                let item = program.steps[values]
                    .ty
                    .vector_element()
                    .ok_or("queue input")?;
                let ty = self.queue_type(function.name == "new_heap", &item)?;
                format!("{ty}({})", names[values])
            }
            "queue_len" => {
                self.includes.insert("stdint.h");
                format!("static_cast<int64_t>({}.values.size())", arg("state")?)
            }
            "queue_push" => {
                writeln!(
                    self.code,
                    "{pad}{}.push({}, {});",
                    arg("state")?,
                    arg("item")?,
                    arg("front")?
                )
                .unwrap();
                String::new()
            }
            "queue_read" => format!(
                "{}.read({}, {})",
                arg("state")?,
                arg("front")?,
                arg("remove")?
            ),
            _ => return Err("Rust calls".into()),
        })
    }
}
