//! Fixed-width SIMT copy groups and block-scoped split barriers.
use super::*;

pub(super) fn lower(
    text: &mut String,
    globals: &mut String,
    id: usize,
    steps: &[Step],
    value: impl Fn(usize) -> String,
) {
    let Instruction::Apply(Operator::Tensor(op), args) = &steps[id].instruction else {
        unreachable!()
    };
    let dest = value(id);
    match op {
        TensorOp::MBarrier(count) => {
            writeln!(globals,"  llvm.mlir.global internal @bar{id}() {{addr_space = 3 : i32, alignment = 8 : i64}} : i64 {{\n    %init = llvm.mlir.undef : i64\n    llvm.return %init : i64\n  }}").unwrap();
            writeln!(
                text,
                "    {dest} = llvm.mlir.addressof @bar{id} : !llvm.ptr<3>
    %bt{id} = nvvm.read.ptx.sreg.tid.x : i32
    %bz{id} = llvm.mlir.constant(0 : i32) : i32
    %lead{id} = llvm.icmp \"eq\" %bt{id}, %bz{id} : i32
    llvm.cond_br %lead{id}, ^init{id}, ^publish{id}
  ^init{id}:
    %count{id} = llvm.mlir.constant({count} : i32) : i32
    nvvm.mbarrier.init {dest}, %count{id} : !llvm.ptr<3>, i32
    llvm.br ^publish{id}
  ^publish{id}:
    nvvm.barrier"
            )
            .unwrap();
        }
        TensorOp::MArrive => writeln!(
            text,
            "    {dest} = nvvm.mbarrier.arrive {} : !llvm.ptr<3> -> i64",
            value(args[0])
        )
        .unwrap(),
        TensorOp::MTest => writeln!(
            text,
            "    {dest} = nvvm.mbarrier.test.wait {}, {} : !llvm.ptr<3>, i64 -> i1",
            value(args[0]),
            value(args[1])
        )
        .unwrap(),
        TensorOp::MWait => writeln!(
            text,
            "    llvm.br ^wait{id}
  ^wait{id}:
    %ready{id} = nvvm.mbarrier.try_wait {}, {} : !llvm.ptr<3>, i64 -> i1
    llvm.cond_br %ready{id}, ^resume{id}, ^wait{id}
  ^resume{id}:",
            value(args[0]),
            value(args[1])
        )
        .unwrap(),
        TensorOp::CommitGroup => text.push_str("    nvvm.cp.async.commit.group\n"),
        TensorOp::WaitGroup(n) => writeln!(text, "    nvvm.cp.async.wait.group {n}").unwrap(),
        TensorOp::CopyAsync => {
            let (item, size) = if steps[args[0]].ty.tensor_parts().unwrap().1 == &Ty::I64 {
                ("i64", 8)
            } else {
                ("f32", 4)
            };
            let (dst, t, src, i, n) = (
                value(args[0]),
                value(args[1]),
                value(args[2]),
                value(args[3]),
                value(args[4]),
            );
            if args.len() == 7 {
                let bar = value(args[5]);
                let bytes = value(args[6]);
                let bits = if size == 4 { "i32" } else { "i64" };
                // Every lane chooses the same path. A full, aligned block
                // has exactly one issuer. Partial or unaligned blocks do
                // guarded lane stores with no outstanding transactions.
                writeln!(text,"    %zero{id} = llvm.mlir.constant(0 : i64) : i64
    %base{id} = llvm.sub {i}, {t} : i64
    %dim{id} = nvvm.read.ptx.sreg.ntid.x : i32
    %width{id} = llvm.zext %dim{id} : i32 to i64
    %end{id} = llvm.add %base{id}, %width{id} : i64
    %full{id} = llvm.icmp \"sle\" %end{id}, {n} : i64
    %sa{id} = llvm.ptrtoint {src} : !llvm.ptr<1> to i64
    %da{id} = llvm.ptrtoint {dst} : !llvm.ptr<3> to i64
    %addr{id} = llvm.or %sa{id}, %da{id} : i64
    %mask{id} = llvm.mlir.constant(15 : i64) : i64
    %low{id} = llvm.and %addr{id}, %mask{id} : i64
    %aligned{id} = llvm.icmp \"eq\" %low{id}, %zero{id} : i64
    %bulk{id} = llvm.and %aligned{id}, %full{id} : i1
    llvm.cond_br %bulk{id}, ^bulk{id}, ^partial{id}
  ^bulk{id}:
    nvvm.fence.proxy {{kind = #nvvm.proxy_kind<async.shared>, space = #nvvm.shared_space<cta>}}
    nvvm.barrier
    %issuer{id} = llvm.icmp \"eq\" {t}, %zero{id} : i64
    llvm.cond_br %issuer{id}, ^issue{id}, ^copied{id}
  ^issue{id}:
    %tx{id} = llvm.trunc {bytes} : i64 to i32
    %block{id}_src = llvm.getelementptr {src}[%base{id}] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, {item}
    nvvm.mbarrier.expect_tx {bar}, %tx{id} : !llvm.ptr<3>, i32
    nvvm.cp.async.bulk.shared.cluster.global {dst}, %block{id}_src, {bar}, %tx{id} : !llvm.ptr<3>, !llvm.ptr<1>
    llvm.br ^copied{id}
  ^partial{id}:
    %valid{id} = llvm.icmp \"slt\" {i}, {n} : i64
    %fill{id} = llvm.mlir.constant(0 : {bits}) : {bits}
    llvm.cond_br %valid{id}, ^load{id}, ^store{id}(%fill{id} : {bits})
  ^load{id}:
    %p{id}_src = llvm.getelementptr {src}[{i}] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, {item}
    %data{id} = llvm.load %p{id}_src : !llvm.ptr<1> -> {bits}
    llvm.br ^store{id}(%data{id} : {bits})
  ^store{id}(%word{id} : {bits}):
    %p{id} = llvm.getelementptr {dst}[{t}] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, {item}
    llvm.store %word{id}, %p{id} : {bits}, !llvm.ptr<3>
    llvm.br ^copied{id}
  ^copied{id}:").unwrap();
                return;
            }
            // Inactive threads participate in the same commit, wait and
            // barrier. The source byte count of zero zero-fills the slot.
            writeln!(text,"    %cp{id}_valid = llvm.icmp \"slt\" {i}, {n} : i64
    %cp{id}_zero = llvm.mlir.constant(0 : i64) : i64
    %cp{id}_idx = llvm.select %cp{id}_valid, {i}, %cp{id}_zero : i1, i64
    %cp{id}_none = llvm.mlir.constant(0 : i32) : i32
    %cp{id}_all = llvm.mlir.constant({size} : i32) : i32
    %cp{id}_bytes = llvm.select %cp{id}_valid, %cp{id}_all, %cp{id}_none : i1, i32
    %p{id}_src = llvm.getelementptr {src}[%cp{id}_idx] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, {item}
    %p{id} = llvm.getelementptr {dst}[{t}] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, {item}
    nvvm.cp.async.shared.global %p{id}, %p{id}_src, {size}, cache = ca, %cp{id}_bytes : !llvm.ptr<3>, !llvm.ptr<1>, i32").unwrap();
        }
        _ => unreachable!("pipeline op"),
    }
}
