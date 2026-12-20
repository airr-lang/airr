//! Only the bundled queue module can construct or unwrap its private storage.
use super::{Diagnostic, Emitter, Step, Target, Ty, parser, type_name, unsupported};
use crate::ts::expression::STRING_CMP;

#[derive(Clone, Copy)]
pub(crate) enum Op {
    Deque,
    Heap,
    Push,
    Read,
    Len,
}

pub(crate) fn install(file: &mut parser::SourceFile<'_>) {
    for f in &mut file.functions {
        let op = match f.name {
            "new_deque" => Op::Deque,
            "new_heap" => Op::Heap,
            "queue_push" => Op::Push,
            "queue_read" => Op::Read,
            "queue_len" => Op::Len,
            _ => continue,
        };
        super::install(f, Target::Queue(op));
    }
}

const RING: &str = r#"class $Deque<T> {
  private start = 0;
  private slots: (T | undefined)[];
  size: number;
  constructor(values: T[]) {
    this.slots = values.slice();
    this.size = values.length;
  }
  push(item: T, front: boolean) {
    if (this.size === this.slots.length) {
      const next = new Array<T | undefined>(Math.max(8, this.size * 2));
      for (let i = 0; i < this.size; i++) next[i] = this.slots[(this.start + i) % this.size];
      this.slots = next;
      this.start = 0;
    }
    const n = this.slots.length;
    if (front) this.start = (this.start + n - 1) % n;
    this.slots[front ? this.start : (this.start + this.size) % n] = item;
    this.size++;
  }
  read(front: boolean, remove: boolean) {
    if (this.size === 0) return { tag: "None" } as const;
    const i = front ? this.start : (this.start + this.size - 1) % this.slots.length;
    const value = this.slots[i]!;
    if (remove) {
      this.slots[i] = undefined;
      if (front) this.start = (this.start + 1) % this.slots.length;
      this.size--;
    }
    return { tag: "Some", value } as const;
  }
}"#;

const HEAP: &str = r#"class $PriorityQueue<T> {
  private items: T[];
  constructor(values: T[], private less: (a: T, b: T) => boolean) {
    this.items = values.slice();
    for (let i = Math.floor(this.size / 2) - 1; i >= 0; i--) this.sink(i, this.items[i]!);
  }
  get size() { return this.items.length; }
  private sink(i: number, item: T) {
    while (2 * i + 1 < this.size) {
      let child = 2 * i + 1;
      if (child + 1 < this.size && this.less(this.items[child]!, this.items[child+1]!)) child++;
      if (!this.less(item, this.items[child]!)) break;
      this.items[i] = this.items[child]!;
      i = child;
    }
    this.items[i] = item;
  }
  push(item: T) {
    let i = this.size;
    while (i > 0) {
      const parent = Math.floor((i - 1) / 2);
      if (!this.less(this.items[parent]!, item)) break;
      this.items[i] = this.items[parent]!;
      i = parent;
    }
    this.items[i] = item;
  }
  read(_front: boolean, remove: boolean) {
    if (this.size === 0) return { tag: "None" } as const;
    const value = this.items[0]!;
    if (remove) {
      const tail = this.items.pop()!;
      if (this.size > 0) this.sink(0, tail);
    }
    return { tag: "Some", value } as const;
  }
}"#;

const QUEUE: &str = r#"type $Queue = {
  readonly size: number;
  push(item: unknown, front: boolean): void;
  read(front: boolean, remove: boolean): unknown;
};"#;

pub(in crate::ts) fn emit(
    emitter: &mut Emitter,
    step: &Step,
    steps: &[Step],
    ids: &[usize],
    op: Op,
) -> Result<String, Diagnostic> {
    let arg = |i: usize| crate::ts::operand(ids[i]);
    if matches!(op, Op::Deque | Op::Heap) {
        let values = arg(0);
        let item = steps[ids[0]]
            .ty
            .vector_element()
            .ok_or_else(|| unsupported(step, "queue input"))?;
        let less = match item {
            Ty::String | Ty::Char => "(a, b) => $stringCmp(a, b) < 0n",
            Ty::Bool => "(a, b) => !a && b",
            Ty::I64 | Ty::U8 | Ty::Usize => "(a, b) => a < b",
            _ => return Err(unsupported(step, "queue element type")),
        };
        if matches!(op, Op::Deque) {
            emitter.helpers.insert(RING);
            return Ok(format!("new $Deque({values})"));
        }
        emitter.helpers.insert(HEAP);
        if matches!(item, Ty::String | Ty::Char) {
            emitter.helpers.insert(STRING_CMP);
        }
        return Ok(format!("new $PriorityQueue({values}, {less})"));
    }
    emitter.helpers.insert(QUEUE);
    let q = format!("({} as $Queue)", arg(0));
    Ok(match op {
        Op::Len => format!("BigInt({q}.size)"),
        Op::Push => format!("({q}.push({}, {}), null)", arg(1), arg(2)),
        Op::Read => {
            let result = type_name(&step.ty).ok_or_else(|| unsupported(step, "queue result"))?;
            format!("{q}.read({}, {}) as {result}", arg(1), arg(2))
        }
        Op::Deque | Op::Heap => unreachable!(),
    })
}
