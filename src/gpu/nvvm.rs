//! Lower a guarded SIMT instance. Only compiler-generated SSA names, typed
//! constants and fixed opcodes enter the MLIR module.
use crate::check::{Checked, Instruction, Step, Terminator};
use crate::diagnostic::Diagnostic;
use crate::value::{Operator, RustNumber, SimtSignature, TensorKind, TensorOp, Ty, Value};
use airr_native::host_std::tensor::ViewMap;
use std::fmt::Write;
mod philox;
mod pipeline;
mod warp;

fn fail(step: &Step, why: impl Into<String>) -> Diagnostic {
    step.simt_error(why)
}

fn ty(step: &Step) -> Result<&'static str, Diagnostic> {
    match step.ty {
        Ty::I64 => Ok("i64"),
        Ty::Bool => Ok("i1"),
        Ty::RustNumber(RustNumber::F32) => Ok("f32"),
        ref t if let Some(format) = t.float16() => Ok(format),
        ref t if t.is_mbarrier() => Ok("!llvm.ptr<3>"),
        ref t if t.is_mbarrier_token() => Ok("i64"),
        _ if matches!(step.ty.tensor_parts(), Some((TensorKind::Value, _))) => Ok("!llvm.ptr<1>"),
        _ => Err(fail(step, format!("unsupported SIMT value {:?}", step.ty))),
    }
}

fn register(text: &mut String, dest: &str, name: &str, axis: usize) {
    let axis = ["x", "y", "z"][axis];
    writeln!(text, "    {dest}_raw = nvvm.read.ptx.sreg.{name}.{axis} : i32\n    {dest} = llvm.zext {dest}_raw : i32 to i64").unwrap();
}

// Warp membership is defined by the linear thread number within the block,
// including warps that span rows or planes. Compute it once in the entry.
fn linear_thread(text: &mut String, rank: usize) {
    let mut previous = String::new();
    for axis in (0..rank).rev() {
        let next = if axis == 0 {
            "%thread".to_owned()
        } else {
            format!("%linear{axis}")
        };
        if previous.is_empty() {
            register(text, &next, "tid", axis);
        } else {
            register(text, &format!("{next}_dim"), "ntid", axis);
            register(text, &format!("{next}_id"), "tid", axis);
            writeln!(text, "    {next}_base = llvm.mul {previous}, {next}_dim : i64\n    {next} = llvm.add {next}_base, {next}_id : i64").unwrap();
        }
        previous = next;
    }
}

pub(crate) fn lower(
    body: &Checked,
    sig: &SimtSignature,
    rank: usize,
    offsets: &[usize],
) -> Result<String, Diagnostic> {
    let steps = &body.steps;
    let mut globals = String::new();
    if !offsets.is_empty() {
        globals.push_str("  llvm.mlir.global external @airr_shared() {addr_space = 3 : i32, alignment = 16 : i64} : !llvm.array<0 x i8>\n");
    }
    let mut offsets = offsets.iter();
    let mut blocks = vec![String::new(); body.blocks.len()];
    let value = |mut id: usize| {
        while let Instruction::Alias(next) = steps[id].instruction {
            id = next;
        }
        format!("%v{id}")
    };
    for (id, step) in steps.iter().enumerate() {
        let text = &mut blocks[step.block];
        let dest = value(id);
        let (op, args) = match &step.instruction {
            Instruction::BlockArgument(_)
            | Instruction::Alias(_)
            | Instruction::Literal(Value::Null) => continue,
            Instruction::Literal(Value::I64(n)) => {
                writeln!(text, "    {dest} = llvm.mlir.constant({n} : i64) : i64").unwrap();
                continue;
            }
            Instruction::Literal(Value::Bool(b)) => {
                writeln!(text, "    {dest} = llvm.mlir.constant({b}) : i1").unwrap();
                continue;
            }
            Instruction::Apply(Operator::Construct(record), args)
                if record.is_tuple() && args.is_empty() =>
            {
                continue;
            }
            Instruction::Apply(op, args) => (op, args),
            _ => return Err(fail(step, "unsupported instruction in SIMT kernel")),
        };
        use Operator::*;
        match op {
            Tensor(TensorOp::RandomBits) => {
                philox::bits(text, &dest, std::array::from_fn(|i| value(args[i])));
            }
            Tensor(TensorOp::BlockIdx(axis)) => register(text, &dest, "ctaid", *axis),
            Tensor(TensorOp::BlockDim(axis)) => register(text, &dest, "ntid", *axis),
            Tensor(TensorOp::ThreadIdx(axis)) => register(text, &dest, "tid", *axis),
            Tensor(TensorOp::GlobalIdx(axis)) => {
                for (suffix, name) in [("b", "ctaid"), ("d", "ntid"), ("t", "tid")] {
                    register(text, &format!("{dest}_{suffix}"), name, *axis);
                }
                writeln!(text,"    {dest}_base = llvm.mul {dest}_b, {dest}_d : i64\n    {dest} = llvm.add {dest}_base, {dest}_t : i64").unwrap();
            }
            Tensor(TensorOp::Shared(element, n)) => {
                if sig.shared_max != 0 {
                    let start = offsets.next().expect("verified shared allocation");
                    writeln!(text, "    {dest}_base = llvm.mlir.addressof @airr_shared : !llvm.ptr<3>\n    {dest} = llvm.getelementptr {dest}_base[{start}] : (!llvm.ptr<3>) -> !llvm.ptr<3>, i8").unwrap();
                    continue;
                }
                let item = if *element == Ty::I64 { "i64" } else { "f32" };
                let array = format!("!llvm.array<{n} x {item}>");
                writeln!(globals,"  llvm.mlir.global internal @shared{id}() {{addr_space = 3 : i32, alignment = 16 : i64}} : {array} {{\n    %init = llvm.mlir.undef : {array}\n    llvm.return %init : {array}\n  }}").unwrap();
                writeln!(
                    text,
                    "    {dest} = llvm.mlir.addressof @shared{id} : !llvm.ptr<3>"
                )
                .unwrap();
            }
            Tensor(TensorOp::Barrier) => text.push_str("    nvvm.barrier\n"),
            Tensor(
                TensorOp::MBarrier(_)
                | TensorOp::MArrive
                | TensorOp::MTest
                | TensorOp::MWait
                | TensorOp::CopyAsync
                | TensorOp::CommitGroup
                | TensorOp::WaitGroup(_),
            ) => pipeline::lower(text, &mut globals, id, steps, value),
            Tensor(TensorOp::WarpSize) => {
                writeln!(text, "    {dest} = llvm.mlir.constant(32 : i64) : i64").unwrap()
            }
            Tensor(op @ (TensorOp::WarpId | TensorOp::LaneId)) => {
                let op = if *op == TensorOp::WarpId {
                    "udiv"
                } else {
                    "urem"
                };
                writeln!(text, "    {dest}_w = llvm.mlir.constant(32 : i64) : i64\n    {dest} = llvm.{op} %thread, {dest}_w : i64").unwrap();
            }
            Tensor(TensorOp::SyncWarp(mask)) => {
                warp::participants(text, id, sig.block_width, *mask);
                writeln!(text, "    nvvm.bar.warp.sync {dest}_mask : i32").unwrap();
            }
            Tensor(
                op @ (TensorOp::WarpPrefix(_)
                | TensorOp::BlockPrefix(_)
                | TensorOp::BlockBroadcast(_)
                | TensorOp::WarpBroadcast(..)
                | TensorOp::ShuffleUp(..)
                | TensorOp::ShuffleDown(..)
                | TensorOp::ShuffleXor(..)
                | TensorOp::WarpSum
                | TensorOp::BlockSum),
            ) => {
                let mut emitter = warp::Emitter {
                    text,
                    globals: &mut globals,
                    id,
                    item: ty(step)?,
                    width: sig.block_width,
                };
                emitter.emit(op, value(args[0]), sig.check_overflow && !step.proven_safe);
            }
            Tensor(TensorOp::SimtLiteral(bits)) => writeln!(
                text,
                "    {dest} = llvm.mlir.constant(0x{bits:08X} : f32) : f32"
            )
            .unwrap(),
            Tensor(TensorOp::SimtWiden | TensorOp::SimtRound(_)) => {
                let src = ty(&steps[args[0]])?;
                let out = ty(step)?;
                let x = value(args[0]);
                let convert = if out == "f32" { "fpext" } else { "fptrunc" };
                let nan = match out {
                    "f32" => "0x7FC00000",
                    "bf16" => "0x7FC0",
                    "f16" => "0x7E00",
                    _ => return Err(fail(step, "invalid GPU precision conversion")),
                };
                // Normalize converted NaNs independently of device payload
                // choices. A plain 16-bit load/store preserves the raw bits.
                writeln!(text, "    {dest}_raw = llvm.{convert} {x} : {src} to {out}").unwrap();
                writeln!(
                    text,
                    "    {dest}_isnan = llvm.fcmp \"uno\" {x}, {x} : {src}"
                )
                .unwrap();
                writeln!(
                    text,
                    "    {dest}_nan = llvm.mlir.constant({nan} : {out}) : {out}"
                )
                .unwrap();
                writeln!(
                    text,
                    "    {dest} = llvm.select {dest}_isnan, {dest}_nan, {dest}_raw : i1, {out}"
                )
                .unwrap();
            }
            Tensor(TensorOp::SimtMin) => writeln!(
                text,
                "    {dest} = llvm.intr.smin({}, {}) : (i64, i64) -> i64",
                value(args[0]),
                value(args[1])
            )
            .unwrap(),
            Tensor(TensorOp::IndexAdd | TensorOp::IndexSub | TensorOp::IndexMul) => {
                let operation = match op {
                    Tensor(TensorOp::IndexAdd) => "add",
                    Tensor(TensorOp::IndexSub) => "sub",
                    _ => "mul",
                };
                writeln!(
                    text,
                    "    {dest} = llvm.{operation} {}, {} : i64",
                    value(args[0]),
                    value(args[1])
                )
                .unwrap();
            }
            Tensor(TensorOp::SimtLoad | TensorOp::SimtStore) => {
                let item = ty(&steps[args.get(2).copied().unwrap_or(id)])?;
                let mut base = args[0];
                while let Instruction::Alias(next) = steps[base].instruction {
                    base = next;
                }
                let ptr = if matches!(
                    steps[base].instruction,
                    Instruction::Apply(Tensor(TensorOp::Shared(..)), _)
                ) {
                    "!llvm.ptr<3>"
                } else {
                    "!llvm.ptr<1>"
                };
                let mut index = value(args[1]);
                if let Some(slot) = sig
                    .views
                    .iter()
                    .find(|&&i| body.blocks[0].arguments[i] == base)
                {
                    index = ViewMap::emit(text, &format!("view{slot}"), &id.to_string(), &index);
                }
                writeln!(
                    text,
                    "    %p{id} = llvm.getelementptr {}[{index}] : ({ptr}, i64) -> {ptr}, {item}",
                    value(args[0])
                )
                .unwrap();
                if let Some(&v) = args.get(2) {
                    writeln!(text, "    llvm.store {}, %p{id} : {item}, {ptr}", value(v)).unwrap();
                } else {
                    writeln!(text, "    {dest} = llvm.load %p{id} : {ptr} -> {item}").unwrap();
                }
            }
            Add | Sub | Mul | WrappingAdd | WrappingSub | WrappingMul => {
                let t = ty(step)?;
                let prefix = match t {
                    "f32" => "f",
                    "i64"
                        if step.proven_safe
                            || matches!(op, WrappingAdd | WrappingSub | WrappingMul) =>
                    {
                        ""
                    }
                    _ => {
                        return Err(fail(
                            step,
                            "SIMT integer arithmetic requires a range proof or explicit wrapping",
                        ));
                    }
                };
                let name = match op {
                    Add | WrappingAdd => "add",
                    Sub | WrappingSub => "sub",
                    _ => "mul",
                };
                writeln!(
                    text,
                    "    {dest} = llvm.{prefix}{name} {}, {} : {t}",
                    value(args[0]),
                    value(args[1])
                )
                .unwrap();
            }
            Lt | Le | Gt | Ge | Eq | Ne if steps[args[0]].ty == Ty::I64 => {
                let pred = match op {
                    Lt => "slt",
                    Le => "sle",
                    Gt => "sgt",
                    Ge => "sge",
                    Eq => "eq",
                    _ => "ne",
                };
                writeln!(
                    text,
                    "    {dest} = llvm.icmp \"{pred}\" {}, {} : i64",
                    value(args[0]),
                    value(args[1])
                )
                .unwrap();
            }
            _ => {
                return Err(fail(
                    step,
                    format!("{op:?} is not available in a SIMT kernel"),
                ));
            }
        }
    }

    let arguments = |args: &[usize], overflow: bool, jump: bool| -> Result<String, Diagnostic> {
        // A branch or an inlined helper may return unit. It carries no SSA
        // payload, so omit it on both the jump and the destination block.
        let fields = args
            .iter()
            .filter(|&&id| {
                let ty = &steps[id].ty;
                *ty != Ty::Null && !ty.tuple_fields().is_some_and(|fields| fields.is_empty())
            })
            .map(|&id| Ok((value(id), ty(&steps[id])?)))
            .collect::<Result<Vec<_>, Diagnostic>>()?;
        // A block declares typed parameters individually, whereas a
        // branch passes the whole operand list before the type list.
        if jump && !fields.is_empty() {
            let (names, types): (Vec<_>, Vec<_>) = fields.into_iter().unzip();
            return Ok(format!("({}: {})", names.join(", "), types.join(", ")));
        }
        let mut fields: Vec<_> = fields
            .into_iter()
            .map(|(name, t)| format!("{name}: {t}"))
            .collect();
        if overflow {
            fields.push("%overflow: !llvm.ptr<1>".into());
        }
        Ok(if fields.is_empty() {
            String::new()
        } else {
            format!("({})", fields.join(", "))
        })
    };
    let mut text = format!("module {{\n{globals}  llvm.func @airr_simt");
    for (b, block) in body.blocks.iter().enumerate() {
        let mut params = arguments(&block.arguments, b == 0 && sig.check_overflow, false)?;
        if b == 0 {
            if params.is_empty() {
                params.push_str("()");
            }
            if !sig.views.is_empty() {
                params.pop();
                for slot in &sig.views {
                    write!(params, ", {}", ViewMap::params(&format!("view{slot}"))).unwrap();
                }
                params.push(')');
            }
            writeln!(text, "{params} attributes {{nvvm.kernel}} {{").unwrap();
            if sig.block_width != 0 {
                linear_thread(&mut text, rank);
            }
        } else {
            writeln!(text, "  ^bb{b}{params}:").unwrap();
        }
        text.push_str(&blocks[b]);
        match block.end.as_ref() {
            Some(Terminator::Branch { condition, yes, no }) => writeln!(
                text,
                "    llvm.cond_br {}, ^bb{yes}, ^bb{no}",
                value(*condition)
            ),
            Some(Terminator::Jump { to, args }) => {
                writeln!(text, "    llvm.br ^bb{to}{}", arguments(args, false, true)?)
            }
            Some(Terminator::Return) => writeln!(text, "    llvm.return"),
            _ => unreachable!("checked SIMT control flow"),
        }
        .unwrap();
    }
    text.push_str("  }\n}\n");
    Ok(text)
}
