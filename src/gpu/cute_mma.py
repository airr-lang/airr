"""Check the CuTe DSL 4.9.0 precompiled module for the one-warp AirR MMA."""
from cutlass._mlir import ir
from cutlass._mlir.dialects import cute as ct


def require(ok, detail):
    if not ok:
        raise RuntimeError(f"CuTe MMA IR mismatch: {detail}")


def producer(value, name):
    op = getattr(value.owner, "operation", None)
    require(op is not None and op.name == name, f"expected {name}")
    return op


def operands(value, name):
    return tuple(producer(value, name).operands)


def coord(value, shape, *sources):
    args = operands(value, "cute.make_coord")
    require(str(value.type) == f'!cute.coord<"{shape}">' and len(args) == len(sources),
            f"expected coordinate {shape}")
    for arg, source in zip(args, sources):
        producer(arg, "nvvm.read.ptx.sreg." + source)


# Only these auxiliary operations may occur between memory effects. In
# particular an unfamiliar call, loop or write must not disappear from the trace.
PURE = frozenset("""
    cute.assume cute.inttoptr cute.make_shape cute.make_stride cute.make_layout
    cute.make_view cute.get_iter cute.make_atom cute.get_shape cute.get_leaves
    cute.make_tiled_mma cute.static cute.size cute.make_coord cute.crd2idx
    cute.make_tile cute.local_tile cute.tiled.mma.partition cute.mma.make_fragment
    cute.get_layout cute.make_identity_tensor cute.deref_arith_tuple_iter
    cute.get_scalars cute.slice arith.constant arith.cmpi
    nvvm.read.ptx.sreg.tid.x nvvm.read.ptx.sreg.tid.y nvvm.read.ptx.sreg.tid.z
    nvvm.read.ptx.sreg.ctaid.x nvvm.read.ptx.sreg.ctaid.y nvvm.read.ptx.sreg.ctaid.z
""".split())


class Trace:
    def __init__(self, block):
        self.events = (o.operation for o in block.operations if o.operation.name not in PURE)

    def take(self, name):
        op = next(self.events, None)
        require(op is not None and op.name == name, f"expected {name}, got {op.name if op else 'end'}")
        return op

    def finish(self, name):
        end = self.take(name)
        require(next(self.events, None) is None, "unexpected trailing operation")
        return tuple(end.operands)

    def store(self, dst, slot, value=None):
        target, index, actual = self.take("cute.memref.store").operands
        coord(index, slot)
        require(target == dst, "store destination")
        if value is None:
            zero = producer(actual, "arith.constant")
            require(str(zero.attributes["value"]) == "0.000000e+00 : f16", "inactive fill")
        else:
            require(actual == value, "store source")

    def move(self, src, dst, slot):
        op = self.take("cute.memref.load")
        tensor, index = op.operands
        coord(index, slot)
        require(tensor == src, "load source")
        self.store(dst, slot, op.result)


def partition(value, mma, role):
    op = producer(value, "cute.tiled.mma.partition")
    atom, view, lane = op.operands
    require(atom == mma and op.attributes["operand_id"].value == role, "lane partition")
    coord(lane, "?", "tid.x")
    return view


def fragment(value, mma, role, base, shape, group):
    op = producer(value, "cute.mma.make_fragment")
    atom, part = op.operands
    require(atom == mma and op.attributes["operand_id"].value == role, "fragment role")
    tile = partition(part, mma, role)
    view, extent, origin = operands(tile, "cute.local_tile")
    require(view == base and str(extent.type) == f'!cute.tile<"[{shape[0]}:1;{shape[1]}:1]">',
            "tile source or shape")
    if role == 2:
        coord(origin, "(?,?)", "ctaid.x", "ctaid.y")
    else:
        coord(origin, f"(?,{group})", ("ctaid.x", "ctaid.y")[role])
    return part


def masked_move(trace, mma, role, shape, part, reg, slot, live):
    trace.store(reg, slot)
    branch = trace.take("scf.if")
    cmp = producer(branch.operands[0], "arith.cmpi")
    index, width = cmp.operands
    # MLIR integer predicate 2 is signed less-than.
    require(cmp.attributes["predicate"].value == 2 and
            producer(width, "arith.constant").attributes["value"].value == live, "tail predicate")
    leaf, = operands(index, "cute.get_scalars")
    leaves = producer(leaf, "cute.get_leaves")
    require(len(leaves.results) == 2 and leaf == leaves.results[1], "tail axis")
    iterator, = operands(leaves.operands[0], "cute.deref_arith_tuple_iter")
    elem, = operands(iterator, "cute.get_iter")
    identity_part, idx = operands(elem, "cute.slice")
    coord(idx, slot)
    tensor = partition(identity_part, mma, role)
    extent, = operands(tensor, "cute.make_identity_tensor")
    require(str(extent.type) == f'!cute.shape<"({shape[0]},{shape[1]})">', "mask shape")
    yes, no = branch.regions
    for region, load in [(yes, True), (no, False)]:
        block, = region.blocks
        body = Trace(block)
        if load:
            body.move(part, reg, slot)
        require(body.finish("scf.yield") == (reg,), "fragment through tail branch")
    return branch.result


def validate_mma_ir(module, plan):
    # This bridge is a one-shot subprocess. After DSL tracing, request plain
    # SSA values. CuTe's tensor wrappers would emit new IR when reading a value.
    for ty in (ct.MemRefType, ct.CoordTensorType, ct.PtrType, ct.LayoutType, ct.ShapeType,
               ct.IntTupleType, ct.CoordType, ct.StrideType, ct.TileType):
        ir.register_value_caster(ty.get_static_typeid(), replace=True)(lambda v: v)
    for ty in (ir.IntegerType, ir.F32Type, ir.F16Type):
        ir.register_value_caster(ty.static_typeid, replace=True)(lambda v: v)

    gpu, = module.body.operations
    outer, = gpu.regions[0].blocks
    fn, = outer.operations
    require(gpu.operation.name == "gpu.module" and fn.operation.name == "cuda.func", "kernel")
    body, = fn.regions[0].blocks
    ops = [o.operation for o in body.operations]
    views = [o.result for o in ops if o.name == "cute.make_view"]
    mma, = [o.result for o in ops if o.name == "cute.make_tiled_mma"]
    require(str(mma.type) == '!cute.tiled_mma<!cute_nvgpu.sm80.mma<16x8x16, elem_type = (f16, f16, f32) >, atom_layout_MNK = <"(1,1,1):(0,0,0)">, permutation_MNK = <"[_;_;_]">>', "MMA atom")
    m, n, k = plan["shape"]
    require(len(views) == len(body.arguments) == 3, "operand count")
    for arg, view, (rows, cols), stride in zip(body.arguments, views, [(m,k), (n,k), (m,n)],
            [plan["a_stride"], plan["b_stride"][::-1], plan["c_stride"]]):
        ptr, layout = operands(view, "cute.make_view")
        address, = operands(ptr, "cute.inttoptr")
        require(operands(address, "cute.assume") == (arg,), "operand pointer")
        require(str(layout.type) == f'!cute.layout<"({rows},{cols}):({stride[0]},{stride[1]})">',
                "operand shape or stride")
    regs = iter(o.result for o in ops if o.name == "cute.mma.make_fragment")
    trace = Trace(body)
    acc = next(regs)
    output = fragment(acc, mma, 2, views[2], (16,8), None)
    for slot in range(4):
        trace.move(output, acc, slot)
    require(plan["groups"] == [[i, min(16, k-16*i)] for i in range((k+15)//16)], "schedule")
    for group, live in plan["groups"]:
        inputs = []
        for role, shape, slots in [(0, (16,16), 8), (1, (8,16), 4)]:
            reg = next(regs)
            part = fragment(reg, mma, role, views[role], shape, group)
            for slot in range(slots):
                if live == 16:
                    trace.move(part, reg, slot)
                else:
                    reg = masked_move(trace, mma, role, shape, part, reg, slot, live)
            inputs.append(reg)
        gemm = trace.take("cute.gemm")
        require(tuple(gemm.operands) == (mma, acc, *inputs, acc), "MMA inputs or accumulator")
    for slot in range(4):
        trace.move(acc, output, slot)
    require(not trace.finish("cuda.return") and next(regs, None) is None, "kernel exit")
