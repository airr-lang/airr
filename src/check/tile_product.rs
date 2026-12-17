//! Static K blocking. An explicit tile.mma is checked as an ordered
//! sequence of opaque mmaf operations. Only tile.matmul promises a
//! separate f32 multiplication and addition for every logical K.
use super::{matrix::origin, *};
use crate::{check::Checked, modules::Project, value::Product};
use airr_proof_ir::vc::{
    Conditions, Sort, V, digest,
    gpu::{Format, Formula, Node, Op, Target},
};
use serde_json::json;
use std::{collections::BTreeMap, num::NonZeroU32};

#[path = "tile_product_runtime.rs"]
mod runtime;
pub(super) use runtime::verify_runtime;

fn format(t: &Ty) -> Option<Format> {
    match t {
        Ty::RustNumber(RustNumber::F32) => Some(Format::F32),
        ty => match ty.float16()? {
            "bf16" => Some(Format::BF16),
            "f16" => Some(Format::FP16),
            _ => None,
        },
    }
}
fn dtype(f: Format) -> &'static str {
    match f {
        Format::F32 => "f32",
        Format::BF16 => "BF16",
        Format::FP16 => "FP16",
        Format::Mask | Format::E4M3FN | Format::E5M2 | Format::E2M1FN => {
            unreachable!("unsupported matrix input type")
        }
    }
}

impl Compiler<'_, '_> {
    pub(super) fn product_signature(
        &self,
        args: &[usize],
        [height, width]: [usize; 2],
        options: &BTreeMap<&str, usize>,
        body: &Checked,
        pos: Position,
    ) -> Result<(Product, Option<usize>), Diagnostic> {
        let fail = |why| Diagnostic::new("TileError", pos, why);
        if body.blocks.len() != 1
            || body.steps[body.outputs[0]].ty != Ty::Null
            || options.keys().any(|k| {
                !matches!(
                    *k,
                    "out_shape" | "out_dtype" | "k" | "groups" | "group_counts"
                )
            })
        {
            return Err(fail(
                "expected single-block product with groups, group_counts or out_shape, optional k and out_dtype",
            ));
        }
        let mut groups = Vec::new();
        let mut table = None;
        let (batch, m, n, k, bound_k) = if let Some(&v) = options.get("group_counts") {
            if ["groups", "out_shape", "k"]
                .iter()
                .any(|key| options.contains_key(key))
            {
                return Err(fail(
                    "group_counts takes dimensions from A, weights and bias",
                ));
            }
            if self.steps[v].ty.tensor_parts()
                != Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32)))
            {
                return Err(fail("group_counts requires an f32 count vector"));
            }
            table = Some(v);
            (vec![], 0, 0, 0, false)
        } else if let Some(&v) = options.get("groups") {
            if options.contains_key("out_shape") || options.contains_key("k") {
                return Err(fail("groups determines the packed output and every K"));
            }
            if let Some(ty) = self.steps[v].ty.tensor_parts() {
                if ty != (TensorKind::Value, &Ty::I64)
                    || self
                        .static_tile_shape(v)
                        .is_some_and(|s| !matches!(s.as_slice(), [1..=65535, 3]))
                {
                    return Err(fail(
                        "groups expects a host i64 tensor of shape [1..65535, 3]",
                    ));
                }
                if args
                    .iter()
                    .any(|&id| self.static_tile_shape(id).is_some_and(|s| s.len() != 1))
                {
                    return Err(fail(
                        "runtime groups require packed vectors for A, B and bias",
                    ));
                }
                table = Some(v);
            } else {
                let bad = || fail("groups requires constant [M,N,K] triples");
                let Instruction::Apply(Operator::Construct(_) | Operator::Vector, items) =
                    &self.original(v).instruction
                else {
                    return Err(bad());
                };
                if items.is_empty() {
                    return Err(bad());
                }
                for &id in items {
                    let dims = self
                        .tile_sizes(id)
                        .filter(|v| v.len() == 3)
                        .ok_or_else(bad)?;
                    groups.extend(dims);
                }
            }
            (vec![], 0, 0, 0, false)
        } else {
            let output_shape = options
                .get("out_shape")
                .and_then(|&id| self.tile_sizes(id))
                .ok_or_else(|| fail("product requires constant out_shape = [..., M, N]"))?;
            let [batch @ .., m, n] = output_shape.as_slice() else {
                return Err(fail("product requires out_shape = [M, N] or [..., M, N]"));
            };
            let (m, n) = (*m, *n);
            let matrix = |id| -> Option<[usize; 2]> {
                let shape = self.static_tile_shape(id)?;
                shape.strip_prefix(batch)?.try_into().ok()
            };
            for &arg in args {
                if self.static_tile_shape(arg).is_some() && matrix(arg).is_none() {
                    return Err(fail("Tile product requires equal leading batch dimensions"));
                }
            }
            let k = match options.get("k") {
                Some(&id) => Some(
                    self.tile_size(id)
                        .ok_or_else(|| fail("explicit k must be a nonnegative constant"))?,
                ),
                None => matrix(args[0])
                    .map(|s| s[1])
                    .or_else(|| matrix(args[1]).map(|s| s[0])),
            };
            let bound_k = k.is_none();
            let k = k.unwrap_or(0);
            for (&arg, shape) in args.iter().zip([[m, k], [k, n], [m, n]]) {
                if matrix(arg).is_some_and(|s| s != shape) {
                    return Err(fail("Tile product expects [M,K], [K,N] and [M,N]"));
                }
            }
            (batch.to_vec(), m, n, k, bound_k)
        };
        let output = match options.get("out_dtype") {
            None => Ty::RustNumber(RustNumber::F32),
            Some(&id) => self.tensor_dtype(id, pos)?,
        };
        if format(&output).is_none() {
            return Err(fail("Tile product out_dtype must be f32, BF16 or FP16"));
        }
        let steps = &body.steps;
        let params = &body.blocks[0].arguments;
        let at = |id| &steps[origin(steps, id)].instruction;
        let zero = |id| matches!(at(id), Instruction::Literal(Value::I64(0)));
        let coord = |id, axis, one| {
            matches!(at(id),Instruction::Apply(Operator::Tensor(TensorOp::TileId),a) if matches!(at(a[0]),Instruction::Literal(Value::I64(k)) if *k==axis))
                || one && zero(id)
        };
        let mut product = None;
        let mut loads = 0;
        let mut store = None;
        for (id, s) in steps.iter().enumerate() {
            let err = |why| Diagnostic::new("TileError", s.pos, why).in_file(&s.source);
            match &s.instruction {
                Instruction::Apply(
                    Operator::Tensor(TensorOp::TileLoadMatrix(..) | TensorOp::TileLoad),
                    _,
                ) => loads += 1,
                Instruction::Apply(Operator::Tensor(TensorOp::TileProduct(mma, chunk)), a) => {
                    if product.is_some() {
                        return Err(err("expected a single Tile product"));
                    }
                    if (table.is_some() || !groups.is_empty()) && *chunk == 0 {
                        return Err(err("grouped product requires an explicit K block width"));
                    }
                    if !batch.is_empty() && *chunk == 0 {
                        return Err(err("batched product requires an explicit K block width"));
                    }
                    if bound_k && *chunk == 0 {
                        return Err(err(
                            "a product with runtime K needs an explicit block width",
                        ));
                    }
                    let d = if *chunk != 0 {
                        if loads != 0
                            || a.iter()
                                .enumerate()
                                .any(|(i, &id)| origin(steps, id) != params[i])
                        {
                            return Err(err(
                                "blocked product expects the original A, B and bias in order",
                            ));
                        }
                        *chunk
                    } else {
                        let (
                            Instruction::Apply(
                                Operator::Tensor(TensorOp::TileLoadMatrix(h, d)),
                                lhs,
                            ),
                            Instruction::Apply(
                                Operator::Tensor(TensorOp::TileLoadMatrix(d2, w)),
                                rhs,
                            ),
                            Instruction::Apply(Operator::Tensor(TensorOp::TileLoad), bias),
                        ) = (at(a[0]), at(a[1]), at(a[2]))
                        else {
                            return Err(err(
                                "load A and B by index and bias like the output, or specify block",
                            ));
                        };
                        if loads != 3
                            || [*h, *w] != [height, width]
                            || d != d2
                            || k > *d
                            || origin(steps, lhs[0]) != params[0]
                            || origin(steps, rhs[0]) != params[1]
                            || origin(steps, bias[0]) != params[2]
                            || !coord(lhs[1], 0, m <= height)
                            || !zero(lhs[2])
                            || !zero(rhs[1])
                            || !coord(rhs[2], 1, n <= width)
                        {
                            return Err(err(
                                "single product must cover K once and use the output row and column blocks",
                            ));
                        }
                        *d
                    };
                    let sig = Product {
                        groups: groups.clone(),
                        batch: batch.clone(),
                        m,
                        n,
                        k,
                        bound_k,
                        height,
                        width,
                        chunk: d,
                        mma: *mma,
                        output: output.clone(),
                        post: Default::default(),
                    };
                    sig.plan(&[])
                        .grid()
                        .map_err(|e| Diagnostic::new("TileError", s.pos, e.to_string()))?;
                    product = Some((id, sig, loads));
                }
                Instruction::Apply(Operator::Tensor(TensorOp::TileStore), a) => {
                    if store.replace(origin(steps, a[1])).is_some() {
                        return Err(err("store the product once"));
                    }
                }
                Instruction::Apply(Operator::Tensor(TensorOp::TileMath(_)), _)
                    if product.is_some() => {}
                Instruction::Apply(Operator::Neg, _)
                    if pointwise::constant(steps, id).is_some() => {}
                Instruction::BlockArgument(_)
                | Instruction::Alias(_)
                | Instruction::Literal(
                    Value::I64(_) | Value::F64(_) | Value::Bool(_) | Value::Null,
                )
                | Instruction::Apply(
                    Operator::Construct(_) | Operator::Vector | Operator::Tensor(TensorOp::TileId),
                    _,
                ) => (),
                _ => return Err(err("unsupported operation in Tile product")),
            }
        }
        let Some((id, mut sig, used)) = product else {
            return Err(fail("expected tile.matmul or tile.mma"));
        };
        if store.is_none() || loads != used {
            return Err(fail("store the product exactly once without unused loads"));
        }
        sig.post = pointwise::epilogue(body, id, [height, width], pos)?;
        if let Some(&id) = options.get("group_counts") {
            let shapes = [args[0], args[1], args[2], id].map(|i| self.static_tile_shape(i));
            let bad = || fail("group_counts expects [R,K], [G,K,N], [R,N] and [G]");
            // Check every shared axis even if one of the inputs comes from
            // a runtime histogram or an opaque layout. Unknown lengths use
            // the minimum legal size here and are rebound before submission.
            let mut dims = [None; 4];
            let axes: [&[usize]; 4] = [&[0, 1], &[2, 1, 3], &[0, 3], &[2]];
            for (shape, axes) in shapes.iter().zip(axes) {
                let Some(shape) = shape else { continue };
                if shape.len() != axes.len() {
                    return Err(bad());
                }
                for (&n, &axis) in shape.iter().zip(axes) {
                    let n = i64::try_from(n).map_err(|_| bad())?;
                    if dims[axis].replace(n).is_some_and(|old| old != n) {
                        return Err(bad());
                    }
                }
            }
            let [r, k, g, n] = dims;
            let (r, k, g, n) = (
                r.unwrap_or(0),
                k.unwrap_or(0),
                g.unwrap_or(1),
                n.unwrap_or(0),
            );
            let post = sig.post.steps();
            sig.plan(&post)
                .count_grid(&[r, k], &[g, k, n], &[r, n], &[g])
                .map_err(|e| Diagnostic::new("TileError", pos, e.to_string()))?;
        }
        if !sig.groups.is_empty() {
            let layout = sig
                .plan(&[])
                .group_layout()
                .map_err(|e| Diagnostic::new("TileError", pos, e.to_string()))?;
            for (&id, n) in args.iter().zip(layout.counts) {
                if self.static_tile_shape(id).is_some_and(|s| s != [n]) {
                    return Err(fail(
                        "grouped Tile product requires exact packed vector lengths",
                    ));
                }
            }
        }
        Ok((sig, table))
    }
}

fn append(f: &mut Formula, op: Op, dtype: Format, operands: Vec<usize>) -> usize {
    let operation = f.nodes.len();
    f.nodes.push(Node {
        operation,
        op,
        dtype,
        operands,
    });
    operation
}

fn term(f: &mut Formula, input: Format, k: usize) -> usize {
    let [a, b] = [1 + 2 * k, 2 + 2 * k].map(|p| {
        let v = append(f, Op::Input(p), input, vec![]);
        if input == Format::F32 {
            v
        } else {
            append(f, Op::Widen, Format::F32, vec![v])
        }
    });
    append(f, Op::Mul, Format::F32, vec![a, b])
}

fn formula(
    sig: &Product,
    prefixes: &[usize],
    input: Format,
    output: Format,
    write: usize,
    types: &[airr_host_std::tensor::TileType],
    logical: Option<[usize; 2]>,
) -> Target {
    let mut device = Formula::default();
    let mut reference = Formula::default();
    let mut inputs = BTreeMap::from([(0, Format::F32)]);
    let mut actual = append(&mut device, Op::Input(0), Format::F32, vec![]);
    let mut expected = append(&mut reference, Op::Input(0), Format::F32, vec![]);
    let mma = |start, end| Op::Mma {
        start,
        end,
        width: sig.chunk,
        format: input,
    };
    let mut start = 0;
    for (group, &end) in prefixes.iter().enumerate() {
        if sig.mma {
            actual = append(&mut device, mma(start, end), Format::F32, vec![actual]);
        } else {
            for lane in 0..end - start {
                let v = term(&mut device, input, group * sig.chunk + lane);
                actual = append(&mut device, Op::Add, Format::F32, vec![actual, v]);
            }
        }
        start = end;
    }
    if sig.mma {
        for k in (0..sig.k).step_by(sig.chunk) {
            expected = append(
                &mut reference,
                mma(k, (k + sig.chunk).min(sig.k)),
                Format::F32,
                vec![expected],
            );
        }
    } else {
        for k in 0..sig.k {
            inputs.insert(1 + 2 * k, input);
            inputs.insert(2 + 2 * k, input);
            let v = term(&mut reference, input, k);
            expected = append(&mut reference, Op::Add, Format::F32, vec![expected, v]);
        }
    }
    // For a symbolic K, verify the strict step for an arbitrary lane
    // predicate, including preservation of the prior f32 bits on padding.
    let masked = logical.is_none() && !sig.mma;
    if masked {
        inputs.insert(3, Format::Mask);
    }
    for (f, mut root) in [(&mut device, actual), (&mut reference, expected)] {
        if masked {
            let live = append(f, Op::Input(3), Format::Mask, vec![]);
            root = append(f, Op::Select, Format::F32, vec![live, root, 0]);
        }
        let mut values = vec![root];
        for (i, node) in sig.post.nodes.iter().enumerate() {
            let args = node.inputs.iter().map(|&v| values[v]).collect();
            let mut next = pointwise::term(
                i + 1,
                Some(node.op.lower()),
                args,
                logical,
                types,
                node.inputs.first().copied(),
            );
            next.operation = f.nodes.len();
            values.push(next.operation);
            f.nodes.push(next);
        }
        let root = values[sig.post.output];
        let id = if output == Format::F32 {
            root
        } else {
            append(f, Op::RoundEven, output, vec![root])
        };
        f.results.push(id);
    }
    Target {
        inputs,
        device,
        reference,
        stores: vec![(write, 3, output)],
    }
}

pub(super) fn verify(
    project: &Project<'_>,
    body: &Checked,
    owner: usize,
    name: &str,
    pos: Position,
    sig: &Product,
    ordinal: i32,
) -> Result<(), Diagnostic> {
    let entry = Entry {
        project,
        body,
        owner,
        name,
        pos,
        ordinal,
    };
    if sig.groups.is_empty() {
        return verify_member(&entry, sig, None);
    }
    let post = sig.post.steps();
    let plan = sig.plan(&post);
    let fail = |e: airr_host_std::tensor::Error| Diagnostic::new("TileError", pos, e.to_string());
    let layout = plan.group_layout().map_err(fail)?;
    let input = format(
        body.steps[body.blocks[0].arguments[0]]
            .ty
            .tensor_parts()
            .unwrap()
            .1,
    )
    .unwrap();
    let ir = plan
        .mlir(dtype(input), dtype(format(&sig.output).unwrap()))
        .map_err(fail)?;
    let hash = digest(ir.as_bytes());
    if project.cfg.vc_report {
        eprintln!(
            "Tile {name} packed groups={} grid={:?} elements={:?}",
            layout.groups.len(),
            layout.grid,
            layout.counts
        );
    }
    let mut member = sig.clone();
    member.groups.clear();
    let mut prefix = [0usize; 3];
    for (index, g) in layout.groups.iter().enumerate() {
        let [m, n, k] = g.shape;
        (member.m, member.n, member.k) = (m, n, k);
        // Independently reconstruct the row-major packing. In particular
        // an empty output can still consume an A or B segment.
        if g.offsets != prefix || g.shape != sig.groups[index * 3..index * 3 + 3] {
            return Err(Diagnostic::new(
                "VerificationError",
                pos,
                "incorrect packed group offset",
            ));
        }
        let next = layout
            .groups
            .get(index + 1)
            .map_or(layout.counts, |g| g.offsets);
        verify_member(
            &entry,
            &member,
            Some(Group {
                index,
                offsets: g.offsets,
                next,
                counts: layout.counts,
                grid: layout.grid,
                hash: &hash,
            }),
        )?;
        for (start, len) in prefix.iter_mut().zip([m * k, k * n, m * n]) {
            *start += len;
        }
    }
    if prefix != layout.counts {
        return Err(Diagnostic::new(
            "VerificationError",
            pos,
            "incomplete packed group coverage",
        ));
    }
    Ok(())
}

struct Entry<'p, 'a> {
    project: &'p Project<'a>,
    body: &'p Checked,
    owner: usize,
    name: &'p str,
    pos: Position,
    ordinal: i32,
}

#[derive(Clone, Copy, serde::Serialize)]
struct Group<'a> {
    index: usize,
    offsets: [usize; 3],
    next: [usize; 3],
    counts: [usize; 3],
    grid: [u32; 3],
    #[serde(skip)]
    hash: &'a str,
}

fn verify_member(
    entry: &Entry<'_, '_>,
    sig: &Product,
    packed: Option<Group<'_>>,
) -> Result<(), Diagnostic> {
    let Entry {
        project,
        body,
        owner,
        name,
        pos,
        ordinal,
    } = *entry;
    let post = sig.post.steps();
    let plan = sig.plan(&post);
    let fail = |e: airr_host_std::tensor::Error| Diagnostic::new("TileError", pos, e.to_string());
    let grid = plan.grid().map_err(fail)?;
    let prefixes = plan.prefixes().map_err(fail)?;
    let input = format(
        body.steps[body.blocks[0].arguments[0]]
            .ty
            .tensor_parts()
            .unwrap()
            .1,
    )
    .unwrap();
    let output = format(&sig.output).unwrap();
    let find = |predicate: fn(&TensorOp) -> bool| {
        body.steps.iter().position(|s|matches!(&s.instruction,Instruction::Apply(Operator::Tensor(t),_) if predicate(t))).unwrap()
    };
    let op = find(|op| matches!(op, TensorOp::TileProduct(..)));
    let write = find(|op| matches!(op, TensorOp::TileStore));
    let post_types = airr_host_std::tensor::tile_types(
        [sig.height, sig.width],
        [sig.m, sig.n],
        1,
        &post,
        sig.post.output,
    )
    .map_err(fail)?;
    if project.cfg.vc_report && !post.is_empty() {
        eprintln!(
            "Tile {name} fused_ops={} before_write={output:?}",
            post.len()
        );
    }
    let numeric = (!sig.bound_k).then(|| {
        formula(
            sig,
            &prefixes,
            input,
            output,
            write,
            &post_types,
            Some([sig.m, sig.n]),
        )
    });
    let mut vc = Conditions::default();
    let mut operations = vec![];
    let mut fresh = || std::array::from_fn::<_, 3, _>(|_| vc.fresh(Sort::Int));
    let (b, t, e, other) = (fresh(), fresh(), fresh(), fresh());
    let k_len = if sig.bound_k {
        vc.fresh(Sort::Int)
    } else {
        V::from(sig.k)
    };
    let z = vc.fresh(Sort::Int);
    let next_batch = vc.fresh(Sort::Int);
    let batches = grid[2] as usize;
    let capacity = sig.chunk * 256;
    let k_bound = k_len.between(
        0usize,
        if sig.mma {
            capacity
        } else {
            capacity.min(4096)
        },
    );
    let mut prove = |id: usize, kind: &str, facts: &[V], goal: V| {
        let site = body.steps[id].pos;
        vc.push(site.line, site.column, kind, facts, &goal);
        operations.push(id);
    };
    if let Some(g) = packed {
        let launched = [
            b[0].index(&(grid[0] as usize).into()),
            b[1].index(&(grid[1] as usize).into()),
            z.eqv(g.index),
        ];
        prove(
            write,
            "group_grid_coverage",
            &launched,
            b[0].index(&(g.grid[0] as usize).into())
                .and(b[1].index(&(g.grid[1] as usize).into()))
                .and(z.index(&(g.grid[2] as usize).into())),
        );
        prove(
            write,
            "group_unique_plane",
            &[z.eqv(g.index), z.eqv(&next_batch)],
            next_batch.eqv(g.index),
        );
        for (i, len) in [sig.m * sig.k, sig.k * sig.n, sig.m * sig.n]
            .into_iter()
            .enumerate()
        {
            prove(
                write,
                "group_packed_prefix",
                &[],
                V::from(g.offsets[i])
                    .plus(len)
                    .eqv(g.next[i])
                    .and(V::from(g.next[i]).le(g.counts[i])),
            );
        }
    }
    let dimensions = [sig.m, sig.n, sig.k];
    let lengths = [V::from(sig.m), V::from(sig.n), k_len.clone()];
    let groups = [
        grid[0] as usize,
        grid[1] as usize,
        if sig.bound_k { 256 } else { prefixes.len() },
    ];
    let mut domains = vec![];
    let [row, col, k] = std::array::from_fn(|axis| {
        let w = plan.block[axis];
        let g = V::from(groups[axis]);
        let i = b[axis].times(w).plus(&t[axis]);
        let mut live = vec![b[axis].index(&g), t[axis].index(&w.into())];
        let id = if axis == 2 { op } else { write };
        let mut coverage = vec![e[axis].index(&lengths[axis])];
        if sig.bound_k && axis == 2 {
            coverage.push(k_bound.clone());
            live.push(k_bound.clone());
        }
        prove(id, "axis_fits", &live, i.between(0, i64::MAX));
        let elem = &e[axis];
        let (q, r) = elem.div_rem_positive(NonZeroU32::new(w as u32).unwrap());
        prove(
            id,
            "axis_coverage",
            &coverage,
            q.index(&g)
                .and(r.index(&w.into()))
                .and(q.times(w).plus(r).eqv(elem)),
        );
        let mut same = live.clone();
        let other = &other[axis];
        same.extend([
            other.index(&g),
            i.between(other.times(w), other.times(w).plus(w - 1)),
        ]);
        prove(
            id,
            "axis_unique",
            &same,
            b[axis]
                .eqv(other)
                .and(i.minus(other.times(w)).eqv(&t[axis])),
        );
        live.push(i.lt(&lengths[axis]));
        domains.push(live);
        i
    });
    let bytes = |x: Format| if x == Format::F32 { 4usize } else { 2 };
    let span = |a: &V, c: &V, stride: usize, width: usize| a.times(stride).plus(c).times(width);
    for (id, kind, ax, ay, x, y, size) in [
        (op, "read_a", 0, 2, &row, &k, bytes(input)),
        (op, "read_b", 2, 1, &k, &col, bytes(input)),
        (op, "read_bias", 0, 1, &row, &col, 4),
        (write, "write_result", 0, 1, &row, &col, bytes(output)),
    ] {
        let domain: Vec<_> = domains[ax].iter().chain(&domains[ay]).cloned().collect();
        if sig.bound_k && (ax == 2 || ay == 2) {
            // The product of two variable dimensions is checked by grid()
            // on each binding. Prove the two logical coordinates here.
            prove(
                id,
                kind,
                &domain,
                x.index(&lengths[ax]).and(y.index(&lengths[ay])),
            );
            continue;
        }
        let offset = span(x, y, dimensions[ay], size);
        prove(
            id,
            kind,
            &domain,
            offset
                .between(0, i64::MAX)
                .and(offset.plus(size).le(dimensions[ax] * dimensions[ay] * size)),
        );
        if let Some(g) = packed {
            let buffer = match (ax, ay) {
                (0, 2) => 0,
                (2, 1) => 1,
                _ => 2,
            };
            let start = g.offsets[buffer] * size;
            let global = offset.plus(start);
            prove(
                id,
                "group_byte_range",
                &domain,
                global
                    .between(start, i64::MAX)
                    .and(global.plus(size).le(g.next[buffer] * size))
                    .and(global.plus(size).le(g.counts[buffer] * size)),
            );
        }
        if !sig.batch.is_empty() {
            let plane = dimensions[ax] * dimensions[ay] * size;
            let mut active = domain;
            active.push(z.index(&batches.into()));
            let global = z.times(plane).plus(&offset);
            prove(
                id,
                "batch_byte_range",
                &active,
                global
                    .between(0, i64::MAX)
                    .and(global.plus(size).le(plane * batches)),
            );
        }
    }
    let stride = bytes(output);
    if !sig.batch.is_empty() {
        let planes = sig.m * sig.n * stride;
        let batch_limit = sig.batch.iter().product::<usize>();
        prove(
            write,
            "batch_coverage",
            &[z.index(&batch_limit.into())],
            z.index(&batches.into()),
        );
        prove(
            write,
            "disjoint_batches",
            &[
                z.index(&batches.into()),
                next_batch.index(&batches.into()),
                z.lt(&next_batch),
            ],
            z.times(planes).plus(planes).le(next_batch.times(planes)),
        );
        if project.cfg.vc_report {
            eprintln!("Tile {name} batch={:?} grid={grid:?}", sig.batch);
        }
    }
    let mut pair: Vec<_> = domains[0].iter().chain(&domains[1]).cloned().collect();
    pair.extend([
        other[0].index(&sig.m.into()),
        other[1].index(&sig.n.into()),
        row.lt(&other[0])
            .or(row.eqv(&other[0]).and(col.lt(&other[1]))),
    ]);
    prove(
        write,
        "disjoint_writes",
        &pair,
        span(&row, &col, sig.n, stride)
            .plus(stride)
            .le(span(&other[0], &other[1], sig.n, stride)),
    );
    let full = sig.k / sig.chunk;
    let tail = sig.k % sig.chunk;
    if full >= 2 || sig.bound_k {
        // At entry to group g, the accumulator covers [0,g*chunk).
        let (limit, remainder) = k_len.div_rem_positive(NonZeroU32::new(sig.chunk as u32).unwrap());
        let g = &b[2];
        let before = g.times(sig.chunk);
        let after = g.plus(1usize).times(sig.chunk);
        let running = [k_bound.clone(), g.index(&limit)];
        prove(op, "k_loop_initial", &[g.eqv(0usize)], before.eqv(0usize));
        prove(
            op,
            "k_loop_step",
            &running,
            after
                .eqv(before.plus(sig.chunk))
                .and(after.le(&k_len))
                .and(before.lt(&after)),
        );
        prove(
            op,
            "k_loop_decreases",
            &running,
            V::from(0usize)
                .le(limit.minus(g.plus(1usize)))
                .and(limit.minus(g.plus(1usize)).lt(limit.minus(g))),
        );
        prove(
            op,
            "k_loop_exit",
            &[k_bound.clone(), g.eqv(&limit)],
            before
                .plus(&remainder)
                .eqv(&k_len)
                .and(remainder.index(&sig.chunk.into())),
        );
        prove(
            op,
            "k_tail_lanes",
            &[
                k_bound.clone(),
                g.eqv(&limit),
                t[2].index(&sig.chunk.into()),
            ],
            k.lt(&k_len).eqv(t[2].lt(&remainder)),
        );
    }
    if sig.bound_k {
        if project.cfg.vc_report {
            eprintln!(
                "Tile {name} symbolic K chunk={} checked at binding",
                sig.chunk
            );
        }
        let target = json!({"model":"tile-product-bound-v1","module":owner,"function":name,"position":pos,
            "device":{"ordinal":ordinal,"signature":sig,"input":input,"grid":grid,"k_from":"A.cols=B.rows","max_groups":256},
            "variables":{"batch":z,"other_batch":next_batch,"block":b,"lane":t,"element":e,"other":other,"length":k_len},
            "goal_operations":operations,"conditions":vc});
        return project
            .contracts
            .borrow_mut()
            .check_device(project, name, pos, &vc, target, None);
    }
    let mut start = 0;
    for (group, &end) in prefixes.iter().enumerate() {
        let local = t[2].clone();
        let global = local.plus(group * sig.chunk);
        let active = global.lt(sig.k);
        let prefix = global.between(start, end - 1);
        prove(
            op,
            "accumulated_k_prefix",
            &[local.index(&sig.chunk.into())],
            active
                .implies(prefix.clone())
                .and(prefix.implies(active.clone())),
        );
        start = end;
    }
    prove(op, "complete_k_prefix", &[], V::from(start).eqv(sig.k));
    let cfg = &project.cfg;
    if cfg.vc_report {
        if full >= 2 {
            eprintln!(
                "Tile {name} k_loop groups={full} chunk={} tail={tail} carry=F32,token",
                sig.chunk
            );
        }
        let arithmetic = if sig.mma {
            "opaque_mmaf"
        } else {
            "ordered_mul_add"
        };
        eprintln!(
            "Tile {name} arithmetic={arithmetic} prefixes={prefixes:?} input={input:?} accumulator=F32 output={output:?}"
        );
    }
    let target = if cfg.vc_trace || cfg.vc_output.is_some() || cfg.vc_input.is_some() {
        let hash = if let Some(g) = packed {
            g.hash.to_owned()
        } else {
            digest(
                plan.mlir(dtype(input), dtype(output))
                    .map_err(fail)?
                    .as_bytes(),
            )
        };
        let mut target = json!({"model":"tile-product-v1","module":owner,"function":name,"position":pos,
            "device":{"ordinal":ordinal,"signature":sig,"input":input,"grid":grid,"prefixes":prefixes,"loop_groups":if full>=2 {full} else {0},"tail":tail,"mlir_digest":hash},
            "variables":{"batch":z,"other_batch":next_batch,"block":b,"lane":t,"element":e,"other":other},
            "goal_operations":operations,"conditions":vc});
        if let Some(g) = packed {
            target["model"] = json!("tile-grouped-v1");
            target["device"]["group"] = json!(g);
        }
        target
    } else {
        serde_json::Value::Null
    };
    project
        .contracts
        .borrow_mut()
        .check_device(project, name, pos, &vc, target, numeric.as_ref())
}
