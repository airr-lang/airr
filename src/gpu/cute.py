"""Offline CuTe DSL bridge. The input is a validated numeric AirR launch plan."""
import json
from pathlib import Path
import re

import cutlass
from cutlass import cute, Int32
from cutlass.compiler import ArtifactType, TargetKind, CuteCompiler
from cutlass._mlir import ir

if cutlass.__version__ != "4.9.0":
    raise RuntimeError(f"expected CuTe DSL 4.9.0, found {cutlass.__version__}")

plan = json.loads(Path("plan.json").read_text())


@cute.jit
def airr_copy(ip: cutlass.Int64, op: cutlass.Int64):
    src = cute.make_tensor(
        cute.make_ptr(Int32, ip, cutlass.AddressSpace.gmem, assumed_align=4),
        cute.make_layout(shape, stride=src_stride),
    )
    dst = cute.make_tensor(
        cute.make_ptr(Int32, op, cutlass.AddressSpace.gmem, assumed_align=4),
        cute.make_layout(shape, stride=dst_stride),
    )
    bx, by, _ = cute.arch.block_idx()
    tx, _, _ = cute.arch.thread_idx()
    threads = cute.make_layout(thread_shape, stride=thread_stride)
    values = cute.make_layout(value_shape, stride=value_stride)
    tile, _ = cute.make_layout_tv(threads, values)
    atom = cute.make_copy_atom(cute.nvgpu.CopyUniversalOp(), Int32)
    lane = cute.make_tiled_copy_tv(atom, threads, values).get_slice(tx)
    coords = cute.make_identity_tensor(src.shape)
    indices = lane.partition_S(cute.local_tile(coords, tile, (bx, by)))
    a = lane.partition_S(cute.local_tile(src, tile, (bx, by)))
    b = lane.partition_D(cute.local_tile(dst, tile, (bx, by)))
    for i in cutlass.range_constexpr(cute.size(indices)):
        r, c = indices[i]
        if (r < shape[0]) & (c < shape[1]):
            b[i] = a[i]


def check_mma_fragments(mma):
    """Compare CuTe's static thread/value maps with PTX ISA 9.7.16.5.8.

    The logical offsets here have the first coordinate contiguous. The
    physical views use the plan strides later. CuTe indexes B as (N,K).
    """
    a, b, c = mma.tv_layout_A_tiled, mma.tv_layout_B_tiled, mma.tv_layout_C_tiled
    if (cute.size(a), cute.size(b), cute.size(c)) != (256, 128, 128):
        raise RuntimeError("unexpected m16n8k16 fragment size")
    for tid in range(32):
        row, pair = divmod(tid, 4)
        for i in range(8):
            low = 2 * pair + i % 2
            ar = row + 8 * ((i // 2) % 2)
            ak = low + 8 * (i // 4)
            if a((tid, i)) != ar + 16 * ak:
                raise RuntimeError(f"wrong A fragment at lane {tid} slot {i}")
            if i < 4:
                bk = low + 8 * (i // 2)
                if b((tid, i)) != row + 8 * bk:
                    raise RuntimeError(f"wrong B fragment at lane {tid} slot {i}")
                if c((tid, i)) != ar + 16 * low:
                    raise RuntimeError(f"wrong C fragment at lane {tid} slot {i}")


@cute.jit
def airr_mma(ap: cutlass.Int64, bp: cutlass.Int64, cp: cutlass.Int64):
    a = cute.make_tensor(
        cute.make_ptr(cutlass.Float16, ap, cutlass.AddressSpace.gmem, assumed_align=2),
        cute.make_layout((m, k), stride=a_stride),
    )
    b = cute.make_tensor(
        cute.make_ptr(cutlass.Float16, bp, cutlass.AddressSpace.gmem, assumed_align=2),
        cute.make_layout((n, k), stride=b_stride),
    )
    c = cute.make_tensor(
        cute.make_ptr(cutlass.Float32, cp, cutlass.AddressSpace.gmem, assumed_align=4),
        cute.make_layout((m, n), stride=c_stride),
    )
    tx, _, _ = cute.arch.thread_idx()
    op = cute.nvgpu.warp.MmaF16BF16Op(cutlass.Float16, cutlass.Float32, (16, 8, 16))
    mma = cute.make_tiled_mma(op)
    check_mma_fragments(mma)
    lane = mma.get_slice(tx)
    bx, by, _ = cute.arch.block_idx()
    cc = lane.partition_C(cute.local_tile(c, (16, 8), (bx, by)))
    fc = mma.make_fragment_C(cc)
    for i in cutlass.range_constexpr(cute.size(cc)):
        fc[i] = cc[i]
    for step in cutlass.range_constexpr(len(groups)):
        group = groups[step][0]
        live = groups[step][1]
        aa = lane.partition_A(cute.local_tile(a, (16, 16), (bx, group)))
        bb = lane.partition_B(cute.local_tile(b, (8, 16), (by, group)))
        fa = mma.make_fragment_A(aa)
        fb = mma.make_fragment_B(bb)
        if cutlass.const_expr(live == 16):
            for i in cutlass.range_constexpr(cute.size(aa)):
                fa[i] = aa[i]
            for i in cutlass.range_constexpr(cute.size(bb)):
                fb[i] = bb[i]
        else:
            # Predicate the load itself. Masking after the load would read
            # the next row or run past the end of the last row.
            ca = lane.partition_A(cute.make_identity_tensor((16, 16)))
            cb = lane.partition_B(cute.make_identity_tensor((8, 16)))
            for i in cutlass.range_constexpr(cute.size(aa)):
                fa[i] = cutlass.Float16(0)
                if ca[i][1] < live:
                    fa[i] = aa[i]
            for i in cutlass.range_constexpr(cute.size(bb)):
                fb[i] = cutlass.Float16(0)
                if cb[i][1] < live:
                    fb[i] = bb[i]
        cute.gemm(mma, fc, fa, fb, fc)
    for i in cutlass.range_constexpr(cute.size(cc)):
        cc[i] = fc[i]


def compile_device(kernel, arity):
    args = [cutlass.Int64(0) for _ in range(arity)]
    pre = cute.compile.compile_to(
        ArtifactType.PreCompiledMlir, kernel, *args,
        target_kind=TargetKind.Device, options="--gpu-arch=sm_121a",
    )
    with ir.Context():
        module = ir.Module.parse(pre.get_bitcode())
        module.operation.verify()
        if plan["kind"] == "Mma":
            validate_mma_ir(module, plan)
        Path("kernel.mlir").write_text(str(module))

    compiler = CuteCompiler()
    compiler.set_device_target("sm_121a")
    ptx = compiler.compile_to(pre, ArtifactType.Ptx).get_ptx()
    # TargetKind.Device exports a device function. Give the driver a kernel
    # entry point with the same pointer ABI, without a Python host stub.
    symbol = "cutlass_" + kernel.__name__ + "_" * arity
    params = r"\s*,\s*".join([r"\.param\s+\.b64\s+\w+"] * arity)
    if not re.search(rf"\.visible\s+\.func\s+{symbol}\(\s*{params}\s*\)", ptx):
        raise RuntimeError(f"unexpected CuTe device ABI for {symbol}")
    inputs = ", ".join(f".param .b64 p{i}" for i in range(arity))
    regs = ", ".join(f"a{i}" for i in range(arity))
    loads = "\n".join(f"    ld.param.b64 a{i}, [p{i}];" for i in range(arity))
    Path("kernel.ptx").write_text(ptx + f"""
.visible .entry airr_cute({inputs})
{{
    .reg .b64 {regs};
{loads}
    call.uni {symbol}, ({regs});
    ret;
}}
""")


if plan["kind"] == "Copy":
    shape = tuple(plan["shape"])
    src_stride = tuple(plan["src_stride"])
    dst_stride = tuple(plan["dst_stride"])
    thread_shape, thread_stride = map(tuple, plan["threads"])
    value_shape, value_stride = map(tuple, plan["values"])
    compile_device(airr_copy, 2)
elif plan["kind"] == "Mma":
    m, n, k = plan["shape"]
    groups = tuple(map(tuple, plan["groups"]))
    a_stride = tuple(plan["a_stride"])
    # The math view B[K,N] and the atom's B[N,K] share one allocation.
    b_stride = tuple(reversed(plan["b_stride"]))
    c_stride = tuple(plan["c_stride"])
    compile_device(airr_mma, 3)
else:
    raise RuntimeError("unsupported CuTe plan")
