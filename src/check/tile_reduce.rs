//! Check a rectangular input and a single rank-one output. A tile.load
//! names just one input tile. A reduction over a full input explicitly
//! specifies the width of each consecutive chunk.
use super::{matrix::origin, *};
use crate::{
    check::Checked,
    modules::Project,
    value::{Fold, Reduction},
};
use airr_host_std::tensor::{FoldStep, ReductionStage};
use airr_proof_ir::vc::{
    Conditions, Sort, V, digest,
    gpu::{Format, Formula, Node, Op, Target},
};
use serde_json::json;
use std::{collections::BTreeMap, num::NonZeroU32};

fn error(pos: Position, why: &str) -> Diagnostic {
    Diagnostic::new("TileError", pos, why)
}

impl Compiler<'_, '_> {
    pub(super) fn reduction_launch(
        &self,
        body: &Checked,
        input: usize,
        options: &BTreeMap<&str, usize>,
        width: usize,
        pos: Position,
        ordinal: i32,
    ) -> Result<(TensorOp, Vec<usize>), Diagnostic> {
        let known = self.static_matrix(input);
        let count = self.singleton(options["out_shape"]).unwrap();
        let mut dims = vec![count];
        if let Some(&id) = options.get("input_shape") {
            dims.extend(
                self.tile_pair(id)
                    .ok_or_else(|| error(pos, "expected two input_shape dimensions"))?,
            );
        }
        for &id in &dims {
            if !matches!(self.steps[id].ty, Ty::I64 | Ty::Usize)
                || matches!(self.original(id).instruction, Instruction::Literal(_))
                    && self.tile_size(id).is_none()
            {
                return Err(error(pos, "expected nonnegative integer Tile dimension"));
            }
        }
        if let Some(shape) = known {
            for (&id, actual) in dims[1..].iter().zip(shape) {
                if self.tile_size(id).is_some_and(|n| n != actual) {
                    return Err(error(pos, "Tile reduction input shape mismatch"));
                }
            }
        }
        let shape = options
            .get("input_shape")
            .map_or(known, |&id| self.tile_dimensions(id));
        let (op, axis, chunk, single) = signature(body, width, pos)?;
        let dim = |i| {
            known
                .or(shape)
                .map(|s| s[i])
                .or_else(|| dims.get(1 + i).and_then(|&id| self.tile_size(id)))
        };
        if let (Some(n), Some(m)) = (dim(1 - axis), self.tile_size(count))
            && n != m
        {
            return Err(error(pos, "expected one reduction matching out_shape"));
        }
        if single && dim(axis).is_some_and(|n| n > chunk) {
            return Err(error(pos, "tile.load must cover the reduction axis"));
        }
        if let (Some([rows, cols]), Some(_)) = (shape, self.tile_size(count)) {
            let sig = Reduction {
                op,
                axis,
                rows,
                cols,
                width,
                chunk,
            };
            Ok((TensorOp::LaunchReduction(sig, ordinal), vec![input]))
        } else {
            if width.checked_mul(chunk).is_none_or(|size| size > 1 << 20) {
                return Err(error(pos, "invalid reduction axis or power-of-two block"));
            }
            let mut args = vec![input];
            args.extend(dims);
            Ok((
                TensorOp::LaunchBoundReduction(op, axis, width, chunk, single, ordinal),
                args,
            ))
        }
    }
}

fn signature(
    body: &Checked,
    width: usize,
    pos: Position,
) -> Result<(Fold, usize, usize, bool), Diagnostic> {
    let steps = &body.steps;
    let mut load = None;
    let mut reduce = None;
    let mut written = false;
    for (id, s) in steps.iter().enumerate() {
        let fail = |why| error(s.pos, why).in_file(&s.source);
        match &s.instruction {
            Instruction::Apply(Operator::Tensor(TensorOp::TileLoadMatrix(h, w)), args) => {
                if load.replace((id, [*h, *w], args)).is_some() {
                    return Err(fail("expected a single reduction load"));
                }
            }
            Instruction::Apply(Operator::Tensor(TensorOp::TileReduce(op, axis, chunk)), args) => {
                let axis = *axis;
                if reduce.is_some() {
                    return Err(fail("expected one reduction matching out_shape"));
                }
                let src = origin(steps, args[0]);
                let chunk = if *chunk != 0 {
                    if load.is_some() || src != body.blocks[0].arguments[0] {
                        return Err(fail("block reduction needs the original input"));
                    }
                    *chunk
                } else {
                    let Some((source, block, args)) = load else {
                        return Err(fail("expected tile.load or a block width"));
                    };
                    let along = origin(steps, args[1 + axis]);
                    let outer = origin(steps, args[2 - axis]);
                    if source != src
                        || block[1 - axis] != width
                        || !matches!(
                            steps[along].instruction,
                            Instruction::Literal(Value::I64(0))
                        )
                        || !matches!(
                            steps[outer].instruction,
                            Instruction::Apply(Operator::Tensor(TensorOp::TileId), _)
                        )
                    {
                        return Err(fail(
                            "tile.load must cover the reduction axis from zero and use tile.id(0) on the other axis",
                        ));
                    }
                    if !block[axis].is_power_of_two() {
                        return Err(fail("reduction load requires a power of two"));
                    }
                    block[axis]
                };
                reduce = Some((id, (*op, axis, chunk, load.is_some())));
            }
            Instruction::Apply(Operator::Tensor(TensorOp::TileStore), args) => {
                if written || reduce.map(|(i, _)| i) != Some(origin(steps, args[1])) {
                    return Err(fail("store the reduction exactly once"));
                }
                written = true;
            }
            Instruction::BlockArgument(_)
            | Instruction::Alias(_)
            | Instruction::Literal(Value::I64(_) | Value::Null)
            | Instruction::Apply(
                Operator::Construct(_) | Operator::Vector | Operator::Tensor(TensorOp::TileId),
                _,
            ) => (),
            _ => return Err(fail("unsupported operation in Tile reduction")),
        }
    }
    let Some((_, sig)) = reduce.filter(|_| written) else {
        return Err(error(pos, "expected a reduction and tile.store"));
    };
    Ok(sig)
}

fn node(f: &mut Formula, op: Op, operands: Vec<usize>) -> usize {
    let operation = f.nodes.len();
    f.nodes.push(Node {
        operation,
        op,
        dtype: Format::F32,
        operands,
    });
    operation
}

// Independent definition of pairwise order. The left subtree is the
// largest complete power-of-two prefix strictly smaller than the length.
fn expected(f: &mut Formula, kind: Fold, start: usize, len: usize) -> usize {
    match len {
        0 => node(f, Op::Bits(0), vec![]),
        1 => node(f, Op::Input(start), vec![]),
        _ => {
            let split = (len - 1).ilog2();
            let left = 1 << split;
            let a = expected(f, kind, start, left);
            let b = expected(f, kind, start + left, len - left);
            node(
                f,
                if kind == Fold::Max {
                    Op::MaxPropagateNan
                } else {
                    Op::Add
                },
                vec![a, b],
            )
        }
    }
}

// Each result is checked for an arbitrary complete group or for the
// last partial group. Inputs in later stages denote previous group roots.
fn formula(sig: Reduction, stage: ReductionStage, write: usize) -> Target {
    let mut device = Formula::default();
    let mut reference = Formula::default();
    let mut stores = vec![];
    for n in stage.lengths() {
        let mut roots = vec![];
        for step in stage.steps(n) {
            let id = match step {
                FoldStep::Slice { block, lane } => node(
                    &mut device,
                    Op::Input(block * stage.input.chunk + lane),
                    vec![],
                ),
                FoldStep::Zero => node(&mut device, Op::Bits(0), vec![]),
                FoldStep::Add(a, b) => node(&mut device, Op::Add, vec![roots[a], roots[b]]),
                FoldStep::Max(a, b) => {
                    node(&mut device, Op::MaxPropagateNan, vec![roots[a], roots[b]])
                }
                FoldStep::Mean(a, count) => {
                    let denom = node(&mut device, Op::Bits((count as f32).to_bits()), vec![]);
                    node(&mut device, Op::Div, vec![roots[a], denom])
                }
            };
            roots.push(id);
        }
        device.results.push(*roots.last().unwrap());
        let mut result = expected(&mut reference, sig.op, 0, n);
        if stage.parts == 1 && sig.op == Fold::Mean && n > 0 {
            let original = sig.plan().shape[sig.axis];
            let denom = node(
                &mut reference,
                Op::Bits((original as f32).to_bits()),
                vec![],
            );
            result = node(&mut reference, Op::Div, vec![result, denom]);
        }
        reference.results.push(result);
        stores.push((write, 1, Format::F32));
    }
    Target {
        inputs: (0..stage.span.min(stage.input.shape[stage.input.axis]))
            .map(|k| (k, Format::F32))
            .collect(),
        stores,
        device,
        reference,
    }
}

// The last block and its valid count come from checked Euclidean
// division at binding. Prove coverage and uniqueness for every such
// decomposition. Concrete byte limits and fold trees are checked by stages().
pub(super) fn verify_bound(
    project: &Project<'_>,
    body: &Checked,
    owner: usize,
    name: &str,
    pos: Position,
    op: &TensorOp,
    operands: &[usize],
) -> Result<(), Diagnostic> {
    let TensorOp::LaunchBoundReduction(_, _, width, chunk, _, _) = *op else {
        unreachable!()
    };
    let mut vc = Conditions::default();
    let mut operations = vec![];
    let [n, last, tail, k, b, t, other, lane] = std::array::from_fn(|_| vc.fresh(Sort::Int));
    let mut spans = vec![
        chunk,
        (chunk.min(64) * 16).min(64),
        (((1 << 20) / width) * 16).min(64),
    ];
    spans.sort_unstable();
    spans.dedup();
    for (id, step) in body.steps.iter().enumerate() {
        let Instruction::Apply(Operator::Tensor(operation), _) = &step.instruction else {
            continue;
        };
        let sizes = match operation {
            TensorOp::TileStore => std::slice::from_ref(&width),
            TensorOp::TileReduce(..) => spans.as_slice(),
            _ => continue,
        };
        for &w in sizes {
            let at = step.pos;
            let mut prove = |kind, facts: &[V], goal: V| {
                vc.push(at.line, at.column, kind, facts, &goal);
                operations.push(id);
            };
            let (q, r) = k.div_rem_positive(NonZeroU32::new(w as u32).unwrap());
            let mut facts = vec![
                n.eqv(last.times(w).plus(&tail)),
                V::from(0).le(&last),
                tail.between(1, w),
            ];
            facts.push(k.index(&n));
            prove(
                "axis_coverage",
                &facts,
                q.between(0, &last)
                    .and(r.index(&w.into()))
                    .and(q.times(w).plus(r).eqv(&k)),
            );
            facts.pop();
            facts.extend([b.between(0, &last), t.index(&w.into())]);
            let idx = b.times(w).plus(&t);
            prove(
                "valid_tail",
                &facts,
                idx.lt(&n).eqv(b.lt(&last).or(t.lt(&tail))),
            );
            facts.extend([
                other.between(0, &last),
                lane.index(&w.into()),
                b.lt(&other).or(b.eqv(&other).and(t.lt(&lane))),
            ]);
            prove(
                "axis_unique_writer",
                &facts,
                idx.lt(other.times(w).plus(&lane)),
            );
        }
    }
    if project.cfg.vc_report {
        eprintln!("Tile {name} symbolic reduction block={chunk} pairwise checked at binding");
    }
    let target = json!({
        "model":"tile-reduction-bound-v1", "module":owner, "function":name,"position":pos,
        "device":{"launch":op,"operands":operands,"spans":spans,"order":"adjacent-pairs"},
        "variables":{"length":n,"last":last,"tail":tail,"index":k,"block":b,"lane":t,"other":other,"other_lane":lane},
        "goal_operations":operations, "conditions":vc
    });
    project
        .contracts
        .borrow_mut()
        .check_device(project, name, pos, &vc, target, None)
}

pub(super) fn verify(
    project: &Project<'_>,
    body: &Checked,
    owner: usize,
    name: &str,
    pos: Position,
    sig: Reduction,
    ordinal: i32,
) -> Result<(), Diagnostic> {
    let plan = sig.plan();
    let fail = |e: airr_host_std::tensor::Error| Diagnostic::new("TileError", pos, e.to_string());
    let stages = plan.stages().map_err(fail)?;
    let original = plan.shape[sig.axis];
    let count = plan.shape[1 - sig.axis];
    let op_id = |predicate: fn(&TensorOp) -> bool| {
        body.steps.iter().position(|s| {
            matches!(&s.instruction, Instruction::Apply(Operator::Tensor(t), _) if predicate(t))
        }).expect("checked reduction has a read and a store")
    };
    let read = op_id(|op| matches!(op, TensorOp::TileLoadMatrix(..) | TensorOp::TileReduce(..)));
    let write = op_id(|op| matches!(op, TensorOp::TileStore));
    let mut covered = 1usize;
    for (index, &stage) in stages.iter().enumerate() {
        let input = stage.input;
        let n = input.shape[input.axis];
        let parts = stage.parts;
        let span = stage.span;
        let grid = stage.grid;
        let outer = count.div_ceil(sig.width);
        let numeric = formula(sig, stage, write);
        let mut vc = Conditions::default();
        let mut operations = vec![];
        let [b, t, k, q, l, e, b2, t2, p, p2] = std::array::from_fn(|_| vc.fresh(Sort::Int));
        let mut prove = |op: usize, kind: &str, facts: &[V], goal: V| {
            let at = body.steps[op].pos;
            vc.push(at.line, at.column, kind, facts, &goal);
            operations.push(op);
        };
        let w = sig.width;
        let a = b.times(w).plus(&t);
        let g = V::from(outer);
        let facts = [b.index(&g), t.index(&w.into()), p.index(&parts.into())];
        prove(write, "axis_fits", &facts, a.between(0, i64::MAX));
        let mut live = facts.to_vec();
        live.push(a.lt(count));
        let dest = a.times(parts).plus(&p);
        prove(
            write,
            "no_oob_bytes",
            &live,
            dest.times(4)
                .between(0, i64::MAX)
                .and(dest.times(4).plus(4).le(count * parts * 4)),
        );
        let mut pair = live.clone();
        let other = b2.times(w).plus(&t2);
        pair.extend([
            b2.index(&g),
            t2.index(&w.into()),
            p2.index(&parts.into()),
            b.lt(&b2)
                .or(b.eqv(&b2).and(t.lt(&t2).or(t.eqv(&t2).and(p.lt(&p2))))),
        ]);
        prove(
            write,
            "disjoint_writes",
            &pair,
            dest.plus(1).le(other.times(parts).plus(&p2)),
        );
        for (op, width, limit, groups, element) in [
            (write, w, count, outer, &e),
            (read, input.chunk, n, n.div_ceil(input.chunk), &k),
        ] {
            let (block, lane) = element.div_rem_positive(NonZeroU32::new(width as u32).unwrap());
            prove(
                op,
                if op == read {
                    "all_reduction_terms"
                } else {
                    "writes_all_elems"
                },
                &[element.index(&limit.into())],
                block
                    .index(&groups.into())
                    .and(lane.index(&width.into()))
                    .and(block.times(width).plus(lane).eqv(element)),
            );
        }
        let loads = span.div_ceil(input.chunk);
        let tile = p.times(loads).plus(&q);
        let idx = tile.times(input.chunk).plus(&l);
        live.extend([q.index(&loads.into()), l.index(&input.chunk.into())]);
        if parts > 1 {
            let (part, local) = k.div_rem_positive(NonZeroU32::new(span as u32).unwrap());
            prove(
                read,
                "partial_coverage",
                &[k.index(&n.into())],
                part.index(&parts.into())
                    .and(local.index(&span.into()))
                    .and(part.times(span).plus(local).eqv(&k)),
            );
            prove(
                read,
                "partial_index",
                &live,
                tile.between(0, i32::MAX)
                    .and(idx.eqv(p.times(span).plus(q.times(input.chunk)).plus(&l))),
            );
            let mut full = live.clone();
            full.push(p.lt(parts - 1));
            prove(read, "valid_full_group", &full, idx.lt(n));
            let tail = n - (parts - 1) * span;
            let mut end = live.clone();
            end.push(p.eqv(parts - 1));
            prove(
                read,
                "valid_tail",
                &end,
                idx.lt(n).eqv(q.times(input.chunk).plus(&l).lt(tail)),
            );
        }
        live.push(idx.lt(n));
        let address = if input.axis == 1 {
            a.times(input.shape[1]).plus(&idx)
        } else {
            idx.times(input.shape[1]).plus(&a)
        };
        prove(
            read,
            "no_oob_bytes",
            &live,
            address
                .times(4)
                .between(0, i64::MAX)
                .and(address.times(4).plus(4).le(n * count * 4)),
        );
        if index > 0 {
            let previous = stages[index - 1];
            prove(
                read,
                "partial_handoff",
                &live,
                address
                    .eqv(a.times(previous.parts).plus(&idx))
                    .and(idx.times(covered).lt(original)),
            );
        }
        let cfg = &project.cfg;
        if cfg.vc_report {
            eprintln!(
                "Tile {name} {:?} axis={} count={n} chunks={} pairwise stage={}/{} span={span} parts={parts} divisor={:?}",
                sig.op,
                input.axis,
                n.div_ceil(input.chunk),
                index + 1,
                stages.len(),
                stage.divisor
            );
        }
        let target = if cfg.vc_trace || cfg.vc_output.is_some() || cfg.vc_input.is_some() {
            let model = if stages.len() > 1 {
                "tile-reduction-staged-v1"
            } else {
                "tile-reduction-v1"
            };
            json!({
                "model": model, "module": owner, "function": name, "position": pos,
                "device": {
                    "ordinal": ordinal, "signature": sig, "grid": grid, "count": n,
                    "order": "adjacent-pairs", "stage": index, "shape": input.shape,
                    "axis": input.axis, "chunk": input.chunk, "span": span,
                    "parts": parts, "covered": covered, "lengths": stage.lengths().collect::<Vec<_>>(),
                    "divisor": stage.divisor, "mlir_digest": digest(stage.mlir().as_bytes())
                },
                "variables": {
                    "block": b, "lane": t, "k": k, "chunk": q, "local": l, "element": e,
                    "other_block": b2, "other_lane": t2, "part": p, "other_part": p2
                },
                "goal_operations": operations, "conditions": vc
            })
        } else {
            serde_json::Value::Null
        };
        project.contracts.borrow_mut().check_device(
            project,
            name,
            pos,
            &vc,
            target,
            Some(&numeric),
        )?;
        if parts > 1 {
            covered *= span;
        }
    }
    Ok(())
}
