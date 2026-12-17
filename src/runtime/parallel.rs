use super::{
    Frame, Process,
    buffers::Elements,
    collections::Heap,
    workers::{self, Code, Worker},
};
use crate::{
    diagnostic::Diagnostic,
    value::{Element, ThreadOp, Ty, Value},
};
use airr_host_std::parallel::pool;
use rayon::{ThreadPool, prelude::*};
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

// Strings and aggregates use frame-local handles. Transfer their values and
// encode them in the destination heap. Plain columns can copy bytes or words.
#[derive(Clone, Copy)]
enum Slice<'a> {
    Words(&'a [u64]),
    Bytes(&'a [u8]),
    Values(&'a [Value]),
}
enum Chunk {
    Words(Vec<u64>),
    Bytes(Vec<u8>),
    Values(Vec<Value>),
}
impl<'a> Slice<'a> {
    fn range(self, lo: usize, hi: usize) -> Self {
        match self {
            Self::Words(w) => Self::Words(&w[lo..hi]),
            Self::Bytes(b) => Self::Bytes(&b[lo..hi]),
            Self::Values(v) => Self::Values(&v[lo..hi]),
        }
    }
    fn len(self) -> usize {
        match self {
            Self::Words(w) => w.len(),
            Self::Bytes(b) => b.len(),
            Self::Values(v) => v.len(),
        }
    }
    fn encode(self, heap: &mut Heap) -> u64 {
        match self {
            Self::Words(w) => heap.words(w.to_vec()),
            Self::Bytes(b) => heap.bytes(b.to_vec()),
            Self::Values(values) => {
                let words = values.iter().map(|v| heap.encode(v)).collect();
                heap.words(words)
            }
        }
    }
}
impl Chunk {
    fn decode(heap: &Heap, ty: &Ty, bits: u64) -> Result<Self, Diagnostic> {
        if matches!(ty, Ty::Vector(el) if el.uses_heap()) {
            let Value::Vector(_, values) = decode_value(heap, ty, bits)? else {
                unreachable!()
            };
            return Ok(Self::Values(values.0));
        }
        Ok(match heap.vector_data(bits) {
            Elements::Words(w) => Self::Words(w.to_vec()),
            Elements::Bytes(b) => Self::Bytes(b.to_vec()),
        })
    }
    fn collect(el: &Element, chunks: Vec<Self>, len: usize, heap: &mut Heap) -> u64 {
        match el {
            Element::U8 => {
                let mut all = Vec::with_capacity(len);
                for c in chunks {
                    let Self::Bytes(x) = c else { unreachable!() };
                    all.extend(x);
                }
                heap.bytes(all)
            }
            el if el.uses_heap() => {
                let mut words = Vec::with_capacity(len);
                for c in chunks {
                    let Self::Values(x) = c else { unreachable!() };
                    words.extend(x.iter().map(|value| heap.encode(value)));
                }
                heap.words(words)
            }
            _ => {
                let mut all = Vec::with_capacity(len);
                for c in chunks {
                    let Self::Words(x) = c else { unreachable!() };
                    all.extend(x);
                }
                heap.words(all)
            }
        }
    }
}

fn decode_value(heap: &Heap, ty: &Ty, bits: u64) -> Result<Value, Diagnostic> {
    heap.decode(ty, bits)
        .ok_or_else(|| Diagnostic::compiler("invalid parallel worker value"))
}

struct Job<'a> {
    cancel: Arc<AtomicBool>,
    shared: &'a super::owners::Owners,
    worker: &'a Worker,
    code: &'a Code,
    environment: &'a super::process::Environment,
    callbacks: &'a [Value],
}

impl Job<'_> {
    fn process(&self) -> Result<Process, Diagnostic> {
        let mut p = Process::with_environment(self.environment.clone());
        for v in self.callbacks {
            self.shared
                .share(v, &mut p.owners)
                .map_err(Diagnostic::compiler)?;
        }
        Ok(p)
    }
    fn run<R>(
        &self,
        input: Slice<'_>,
        decode: impl FnOnce(&Heap, &Ty, u64) -> Result<R, Diagnostic>,
    ) -> Result<(R, Process), Diagnostic> {
        let mut process = self.process()?;
        workers::run(
            self.worker,
            &mut process,
            self.code.clone(),
            Some(self.cancel.clone()),
            |heap| {
                // The first argument is the environment of the named chunk function (empty).
                let mut words = vec![heap.words(vec![]), input.encode(heap)];
                words.extend(self.callbacks.iter().map(|v| heap.encode(v)));
                words
            },
            decode,
        )
        .inspect_err(|_| self.cancel.store(true, Ordering::Relaxed))
        .map(|r| (r, process))
    }
}

fn consume(
    frame: &mut Frame<'_>,
    op: &ThreadOp,
    types: &[Ty],
    args: &[u64],
    pool: &ThreadPool,
) -> Result<u64, Diagnostic> {
    let index = match op {
        ThreadOp::Collect(i, ..) | ThreadOp::Reduce(i, ..) => *i,
        _ => unreachable!(),
    };
    let worker = &frame.data.workers[index];
    let heap = &frame.data.heap;
    let values;
    let input = if matches!(&types[0], Ty::Vector(el) if el.uses_heap()) {
        let Value::Vector(_, v) = decode_value(heap, &types[0], args[0])? else {
            unreachable!()
        };
        values = v.0;
        Slice::Values(&values)
    } else {
        match heap.vector_data(args[0]) {
            Elements::Words(w) => Slice::Words(w),
            Elements::Bytes(b) => Slice::Bytes(b),
        }
    };
    let callbacks = types[1..]
        .iter()
        .zip(&args[1..])
        .map(|(ty, &bits)| decode_value(heap, ty, bits))
        .collect::<Result<Vec<_>, _>>()?;
    let environment = frame.host.process.env.clone();
    let code = &frame.code;
    let mut shared = super::owners::Owners::default();
    for v in &callbacks {
        frame
            .host
            .process
            .owners
            .share(v, &mut shared)
            .map_err(Diagnostic::compiler)?;
    }
    let job = Job {
        shared: &shared,
        cancel: Arc::new(AtomicBool::new(false)),
        worker,
        code,
        environment: &environment,
        callbacks: &callbacks,
    };
    let n = input.len();
    let chunk = n.div_ceil(pool.current_num_threads() * 4).max(1024);
    let count = n.div_ceil(chunk);
    let part = |i: usize| input.range(i * chunk, ((i + 1) * chunk).min(n));
    match op {
        ThreadOp::Collect(_, el, _) => {
            let data = pool.install(|| {
                (0..count)
                    .into_par_iter()
                    .map(|i| job.run(part(i), Chunk::decode).map(|(batch, _)| batch))
                    .collect::<Result<Vec<_>, _>>()
            })?;
            Ok(Chunk::collect(el, data, n, &mut frame.data.heap))
        }
        ThreadOp::Reduce(_, reducer, _, _) => {
            let merge = &frame.data.workers[*reducer];
            let fold = |(a, ao), (b, bo)| {
                let mut process = job.process()?;
                process.owners.receive(ao, 0);
                process.owners.receive(bo, 0);
                workers::execute(merge, &[callbacks[2].clone(), a, b], process, code.clone())
            };
            let (result, owners) = pool
                .install(|| {
                    (0..count.max(1))
                        .into_par_iter()
                        .map(|i| {
                            job.run(part(i), decode_value).map(|(v, mut p)| {
                                let o = p.owners.transfer(&v, 0);
                                (v, o)
                            })
                        })
                        .try_reduce_with(fold)
                })
                .expect("at least the identity chunk")?;
            frame.host.process.owners.receive(owners, 0);
            Ok(frame.data.heap.encode(&result))
        }
        _ => unreachable!(),
    }
}

pub(super) fn operation(
    frame: &mut Frame<'_>,
    op: ThreadOp,
    types: &[Ty],
    args: &[u64],
) -> Result<u64, String> {
    let pool = pool()?;
    let result = if let ThreadOp::Fork(a, b, scope, _, _) = op {
        let mut task = |i: usize, index: usize| -> Result<_, String> {
            let v = frame
                .data
                .heap
                .decode(&types[i], args[i])
                .ok_or("invalid join capture")?;
            let process = frame.host.process.worker(&v);
            let worker = frame.data.workers[index].clone();
            let code = frame.code.clone();
            Ok(move || workers::execute(&worker, &[v], process, code))
        };
        let left = task(0, a)?;
        let right = task(1, b)?;
        let (a, b) = pool.install(|| rayon::join(left, right));
        a.and_then(|(a, ao)| {
            b.map(|(b, bo)| {
                frame.host.process.owners.receive(ao, scope);
                frame.host.process.owners.receive(bo, scope);
                let words = vec![frame.data.heap.encode(&a), frame.data.heap.encode(&b)];
                frame.data.heap.words(words)
            })
        })
    } else {
        consume(frame, &op, types, args, pool)
    };
    result.map_err(|e| {
        let msg = e.message.clone();
        frame.propagated = Some(e);
        msg
    })
}
