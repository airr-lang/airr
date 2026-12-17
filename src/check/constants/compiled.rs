//! Lower only pure, checked loops. A project owns the workers and results, so
//! no executable or constant can leak into a later build with different inputs.
mod emit;

use super::{Checked, Diagnostic, Instruction, Operator, Position, Terminator, Ty, Value, Values};
use crate::value::{RustNumber, Text};
use indexmap::{IndexMap, IndexSet};
use rust_repl::{CallError, CallLimits, Config, Module, Profile, Session};
use std::collections::HashMap;
use std::time::{Duration, Instant};

// Check cumulative work between jobs so cold loops can still form a batch.
// Interrupt an individual job only after it has itself spent this long.
const WARMUP: Duration = Duration::from_millis(100);
const MAX_MODULES: usize = 4;
const MAX_SHAPES: usize = 64;
const MAX_RESULTS: usize = 128;
const MAX_WORDS: usize = 16_384;
// Bound both the number of retained checked programs and the size of one
// rustc invocation. Leave room for cold entries alongside every live module.
pub(super) const BATCH_SIZE: usize = 8;
const _: () = assert!(BATCH_SIZE * MAX_MODULES < MAX_SHAPES);

#[derive(Default)]
pub(super) struct Cache {
    limits: CallLimits,
    session: Option<Box<Session>>,
    entries: IndexMap<String, Entry>,
    modules: IndexMap<usize, Module>,
    compiled: usize,
    unavailable: bool,
}

#[derive(Default)]
struct Entry {
    elapsed: Duration,
    function: Option<(usize, String)>,
    results: HashMap<Vec<u64>, (Vec<u64>, usize)>,
    words: usize,
}

pub(super) struct Evaluation {
    program: Checked,
    blocks: Vec<Vec<usize>>,
    pos: Position,
    state: super::Interpreter,
    native: Option<Native>,
}

struct Native {
    body: String,
    inputs: Inputs,
    forced: bool,
}

// All ordinary literals, including loop bounds, travel as data. The generated
// Rust contains only compiler-selected operations, types and numeric indices.
// Strings can currently only be copied or compared for equality. Intern them
// per evaluation so no user text needs to enter the Rust source or worker.
#[derive(Default)]
struct Inputs {
    words: Vec<u64>,
    strings: IndexSet<Text>,
}

impl Inputs {
    fn push(&mut self, value: &Value) -> Option<usize> {
        let word = match value {
            Value::I64(x) => *x as u64,
            Value::Usize(x) => *x as u64,
            Value::I32(x) => *x as u64,
            Value::U8(x) => u64::from(*x),
            Value::Bool(x) => u64::from(*x),
            Value::F64(bits) => *bits,
            Value::String(s) => self.strings.insert_full(s.clone()).0 as u64,
            _ => return None,
        };
        let index = self.words.len();
        self.words.push(word);
        Some(index)
    }

    fn flatten(&mut self, value: &Value) -> Option<()> {
        match value {
            Value::Struct(_, items) | Value::Variant(_, _, items) => {
                if let Value::Variant(_, tag, _) = value {
                    self.words.push(*tag as u64);
                }
                for item in &items.0 {
                    self.flatten(item)?;
                }
            }
            Value::Null => {}
            _ => {
                self.push(value)?;
            }
        }
        Some(())
    }

    fn result(&self, ty: &Ty, words: &[u64]) -> Option<Value> {
        fn read(
            ty: &Ty,
            words: &mut std::slice::Iter<'_, u64>,
            texts: &IndexSet<Text>,
        ) -> Option<Value> {
            if let Ty::Struct(s) = ty {
                let fields =
                    s.0.fields
                        .iter()
                        .map(|field| read(&field.ty, words, texts))
                        .collect::<Option<_>>()?;
                return Some(Value::Struct(s.clone(), Values(fields)));
            }
            if let Ty::Enum(e) = ty {
                let tag = usize::try_from(*words.next()?).ok()?;
                let fields =
                    e.0.variants
                        .get(tag)?
                        .fields
                        .iter()
                        .map(|field| read(field, words, texts))
                        .collect::<Option<_>>()?;
                return Some(Value::Variant(e.clone(), tag, Values(fields)));
            }
            if *ty == Ty::Null {
                return Some(Value::Null);
            }
            let word = *words.next()?;
            Some(match ty {
                Ty::I64 => Value::I64(word as i64),
                Ty::Usize => Value::Usize(word as usize),
                Ty::RustNumber(RustNumber::I32) => Value::I32(word as i32),
                Ty::U8 => Value::U8(u8::try_from(word).ok()?),
                Ty::Bool if word <= 1 => Value::Bool(word != 0),
                Ty::F64 => Value::F64(word),
                Ty::String => Value::String(texts.get_index(word as usize)?.clone()),
                _ => return None,
            })
        }
        let mut words = words.iter();
        let value = read(ty, &mut words, &self.strings)?;
        words.next().is_none().then_some(value)
    }
}

type Outcome = Result<(Vec<u64>, usize), (usize, u64)>;

fn compile(
    session: &mut Option<Box<Session>>,
    source: &str,
    limits: CallLimits,
) -> anyhow::Result<Module> {
    if session.is_none() {
        *session = Some(Box::new(Session::open(Config {
            profile: Profile::Release,
            offline: true,
            toolchain: option_env!("RUSTUP_TOOLCHAIN").map(str::to_owned),
            ..Config::default()
        })?));
    }
    session
        .as_ref()
        .unwrap()
        .compile_with_limits(source, limits)
}

impl Evaluation {
    pub(super) fn new(
        program: Checked,
        pos: Position,
        progress: super::Progress,
        interpreted: bool,
    ) -> Result<Self, Diagnostic> {
        // A nested selector may return a scalar while using local proof
        // handles. Keep the entire proof context out of the native worker.
        let proof = progress.proof_hypotheses.is_some();
        let (blocks, state) = progress.into_parts(&program);
        let native = if proof || interpreted {
            None
        } else {
            Native::prepare(&program, &blocks, pos)?
        };
        Ok(Self {
            program,
            blocks,
            pos,
            state,
            native,
        })
    }
}

impl Native {
    fn prepare(
        program: &Checked,
        blocks: &[Vec<usize>],
        pos: Position,
    ) -> Result<Option<Self>, Diagnostic> {
        if !program
            .blocks
            .iter()
            .enumerate()
            .any(|(i, b)| matches!(b.end, Some(Terminator::Jump { to, .. }) if to <= i))
        {
            return Ok(None);
        }
        let forced = match std::env::var("AIRR_CONST_BACKEND").as_deref() {
            Ok("interpret") => return Ok(None),
            Ok("rust") => true,
            Ok("auto") | Err(_) => false,
            Ok(_) => {
                return Err(Diagnostic::new(
                    "CompileError",
                    pos,
                    "AIRR_CONST_BACKEND expects auto, interpret or rust",
                ));
            }
        };
        let mut inputs = Inputs::default();
        let Some(body) = emit::body(program, blocks, &mut inputs) else {
            if forced {
                return Err(Diagnostic::new(
                    "CompileError",
                    pos,
                    "unsupported loop in Rust const backend",
                ));
            }
            return Ok(None);
        };
        Ok(Some(Self {
            body,
            inputs,
            forced,
        }))
    }
}

impl Cache {
    pub(super) fn new(timeout: usize) -> Self {
        Self {
            limits: CallLimits {
                timeout: Duration::from_secs(timeout as u64),
                ..CallLimits::default()
            },
            ..Self::default()
        }
    }

    fn entry(entries: &mut IndexMap<String, Entry>, body: String) -> &mut Entry {
        if entries.len() >= MAX_SHAPES && !entries.contains_key(&body) {
            let cold = entries.values().position(|e| e.function.is_none()).unwrap();
            entries.shift_remove_index(cold);
        }
        entries.entry(body).or_default()
    }

    pub(super) fn needs_compile(&self, job: &Evaluation) -> bool {
        let Some(native) = &job.native else {
            return false;
        };
        let Some(entry) = self.entries.get(&native.body) else {
            return native.forced;
        };
        entry.function.is_none()
            && !entry.results.contains_key(&native.inputs.words)
            && (native.forced
                || (!self.unavailable
                    && entry.elapsed >= WARMUP
                    && self.modules.len() < MAX_MODULES))
    }

    pub(super) fn compile_batch<'a>(
        &mut self,
        jobs: impl Iterator<Item = &'a Evaluation>,
    ) -> Result<(), Diagnostic> {
        // A nested evaluation may already have compiled one of these loops.
        let bodies: IndexSet<_> = jobs
            .filter(|job| self.needs_compile(job))
            .map(|job| job.native.as_ref().unwrap().body.as_str())
            .collect();
        if bodies.len() > 1 {
            self.build(bodies, None)?;
        }
        Ok(())
    }

    fn build<'a>(
        &mut self,
        bodies: impl IntoIterator<Item = &'a str>,
        forced_at: Option<Position>,
    ) -> Result<(), Diagnostic> {
        let mut source = String::new();
        let mut exports = Vec::new();
        for (index, body) in bodies.into_iter().enumerate() {
            let name = format!("evaluate_{index}");
            source.push_str("pub fn ");
            source.push_str(&name);
            source.push_str(body);
            exports.push((body, name));
        }
        if self.modules.len() == MAX_MODULES {
            // Only forced mode rotates modules. Close the oldest worker
            // before starting another, keeping cached values intact.
            let (old, _) = self.modules.shift_remove_index(0).unwrap();
            for entry in self.entries.values_mut() {
                if matches!(entry.function, Some((i, _)) if i == old) {
                    entry.function = None;
                }
            }
        }
        let module = match compile(&mut self.session, &source, self.limits) {
            Ok(module) => module,
            // Retry rejected batches one initializer at a time, in order.
            Err(_) if exports.len() > 1 => return Ok(()),
            Err(e) => {
                if let Some(pos) = forced_at {
                    return Err(Diagnostic::new(
                        "CompilerError",
                        pos,
                        format!("compiling const loop: {e:#}"),
                    ));
                }
                self.unavailable = true;
                return Ok(());
            }
        };
        self.compiled += 1;
        self.modules.insert(self.compiled, module);
        for (body, name) in exports {
            Self::entry(&mut self.entries, body.to_owned()).function = Some((self.compiled, name));
        }
        crate::snapshots::Snapshots::new(self.compiled).write("const.rs", || Ok(source))
    }

    pub(super) fn evaluate(&mut self, mut job: Evaluation) -> Result<Value, Diagnostic> {
        let pos = job.pos;
        let program = &job.program;
        let Some(Native {
            body,
            inputs,
            forced,
        }) = &job.native
        else {
            return job
                .state
                .finish(program, &job.blocks, pos, None)?
                .ok_or_else(|| Diagnostic::compiler("unexpected pause in const evaluation"));
        };
        let ty = &program.steps[program.outputs[0]].ty;
        loop {
            if self.needs_compile(&job) {
                self.build([body.as_str()], forced.then_some(pos))?;
            }
            let entry = Self::entry(&mut self.entries, body.clone());
            let (value, words, spent) = if let Some((words, spent)) =
                entry.results.get(&inputs.words)
            {
                job.state.charge_total(*spent, pos)?;
                return inputs
                    .result(ty, words)
                    .ok_or_else(|| Diagnostic::compiler("invalid cached constant"));
            } else if let Some((slot, name)) = &entry.function {
                let function = self.modules[slot]
                    .function::<(Vec<u64>, usize), Outcome>(name)
                    .map_err(Diagnostic::compiler)?;
                // Pure code can restart from its original inputs. Only the part
                // beyond the interpreted prefix consumes additional budget.
                let fuel = job.state.budget.remaining.get() + job.state.spent;
                let result = function.call((inputs.words.clone(), fuel)).map_err(|e| {
                    if let CallError::Timeout(duration) = e {
                        return super::exceeded(
                            pos,
                            "const execution time (seconds)",
                            "timeout",
                            duration.as_secs() as usize,
                        );
                    }
                    Diagnostic::new("CompileError", pos, format!("executing const loop: {e}"))
                })?;
                let (words, spent) = result
                    .map_err(|(id, detail)| failure(program, &job.state.budget, pos, id, detail))?;
                job.state.charge_total(spent, pos)?;
                let value = inputs
                    .result(ty, &words)
                    .ok_or_else(|| Diagnostic::compiler("invalid compiled constant"))?;
                (value, words, spent)
            } else {
                let start = Instant::now();
                let deadline =
                    (!self.unavailable && self.modules.len() < MAX_MODULES).then(|| start + WARMUP);
                let mut value = job.state.finish(program, &job.blocks, pos, deadline)?;
                if value.is_none() && job.state.near_exit(program) {
                    value = job.state.finish(program, &job.blocks, pos, None)?;
                }
                entry.elapsed += start.elapsed();
                // Try compiling this invocation. If compilation fails, resume
                // the interpreter from this block with its remaining fuel.
                let Some(value) = value else { continue };
                let mut output = Inputs {
                    strings: inputs.strings.clone(),
                    ..Inputs::default()
                };
                if output.flatten(&value).is_none() {
                    return Ok(value);
                }
                (value, output.words, job.state.spent)
            };
            let size = inputs.words.len() + words.len();
            if entry.words + size <= MAX_WORDS && entry.results.len() < MAX_RESULTS {
                entry.words += size;
                entry.results.insert(inputs.words.clone(), (words, spent));
            }
            return Ok(value);
        }
    }
}

impl super::Interpreter {
    // A cold rustc invocation plus loading the worker can take another
    // 150–200 ms. After 100 ms of interpretation, keep a simple increasing
    // counter loop if at least a third of its iterations are already done.
    // This estimate is only a scheduling hint. Fuel still limits execution.
    fn near_exit(&self, program: &Checked) -> bool {
        let header = match &program.blocks[self.current].end {
            Some(Terminator::Jump { to, .. }) if *to < self.current => *to,
            Some(Terminator::Branch { .. }) => self.current,
            _ => return false,
        };
        let block = &program.blocks[header];
        let Some(Terminator::Branch { condition, yes, .. }) = &block.end else {
            return false;
        };
        let Instruction::Apply(Operator::Lt, args) = &program.steps[*condition].instruction else {
            return false;
        };
        let counter = args[0];
        let Some(slot) = block.arguments.iter().position(|&id| id == counter) else {
            return false;
        };
        let Some(Terminator::Jump { to, args: back }) = &program.blocks[*yes].end else {
            return false;
        };
        if *to != header
            || !matches!(&program.steps[back[slot]].instruction,
            Instruction::Apply(Operator::Add | Operator::WrappingAdd, operands)
                if operands[0] == counter)
        {
            return false;
        }
        let Some(initial) = program.blocks[..header].iter().find_map(|b| match &b.end {
            Some(Terminator::Jump { to, args }) if *to == header => Some(args[slot]),
            _ => None,
        }) else {
            return false;
        };
        let integer = |id: usize| match self.values[id] {
            Value::I64(n) => Some(i128::from(n)),
            Value::Usize(n) => Some(n as i128),
            _ => None,
        };
        match (integer(initial), integer(counter), integer(args[1])) {
            (Some(start), Some(now), Some(end)) => now > start && 3 * (now - start) >= end - start,
            _ => false,
        }
    }

    fn charge_total(&self, total: usize, pos: Position) -> Result<(), Diagnostic> {
        let extra = total
            .checked_sub(self.spent)
            .ok_or_else(|| Diagnostic::compiler("invalid compiled const step count"))?;
        self.budget.charge(extra, pos)
    }
}

// Use the current caller's source positions even when reusing another
// caller's machine code. A step id past the last instruction denotes fuel.
fn failure(
    program: &Checked,
    budget: &super::Budget,
    pos: Position,
    id: usize,
    detail: u64,
) -> Diagnostic {
    let Some(step) = program.steps.get(id) else {
        return budget.exhausted(pos);
    };
    let err = match &step.instruction {
        Instruction::Apply(Operator::Index | Operator::SetElement, args) => {
            let index = if program.steps[args[1]].ty == Ty::Usize {
                Value::Usize(detail as usize)
            } else {
                Value::I64(detail as i64)
            };
            let (_, len) = program.steps[args[0]].ty.array_parts().unwrap();
            super::index_error(step.pos, &index, len)
        }
        Instruction::Apply(_, args) if args.iter().any(|&a| program.steps[a].ty == Ty::F64) => {
            super::precision_loss(step.pos)
        }
        Instruction::Apply(Operator::Div | Operator::Rem, _) if detail == 0 => {
            super::zero_divisor(step.pos)
        }
        Instruction::Apply(Operator::Payload(..), _) => super::unsupported(step),
        _ => super::overflow(step.pos),
    };
    err.in_file(&step.source)
}
