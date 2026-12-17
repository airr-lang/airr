//! An inductive scan of a whole axis. For length N and width W the next
//! level has floor((N-1)/W) entries. Only actual boundaries get a carry.
use super::{matrix::origin, *};
use crate::check::Checked;
use airr_host_std::tensor::{TileMath, TileScan};
use airr_proof_ir::vc::{
    Conditions, Sort, V, digest,
    gpu::{Format, Formula, Node, Op, Target},
};
use serde_json::json;
use std::num::NonZeroU32;

pub(super) fn direct(body: &Checked) -> bool {
    body.steps.iter().any(|s| {
        matches!(&s.instruction,
        Instruction::Apply(Operator::Tensor(TensorOp::TileMath(TileFn::Scan(..))), args)
        if origin(&body.steps,args[0]) == body.blocks[0].arguments[0])
    })
}

impl Compiler<'_, '_> {
    pub(super) fn scan_launch(
        &self,
        body: &Checked,
        input: usize,
        block: [usize; 2],
        pointwise::Launch {
            owner,
            name,
            pos,
            ordinal,
            ..
        }: pointwise::Launch<'_>,
    ) -> Result<TensorOp, Diagnostic> {
        let fail = || {
            Diagnostic::new(
                "TileError",
                pos,
                "store one whole-axis tile.cumsum of the original matrix",
            )
        };
        let mut scan = None;
        let mut store = None;
        let arg = |v| origin(&body.steps, v);
        for (i, s) in body.steps.iter().enumerate() {
            match &s.instruction {
                Instruction::Apply(
                    Operator::Tensor(TensorOp::TileMath(TileFn::Scan(axis, reverse))),
                    args,
                ) if scan.is_none() && arg(args[0]) == body.blocks[0].arguments[0] => {
                    scan = Some((i, *axis, *reverse));
                }
                Instruction::Apply(Operator::Tensor(TensorOp::TileStore), args)
                    if store.is_none()
                        && arg(args[0]) == body.blocks[0].arguments[1]
                        && scan.is_some_and(|(v, _, _)| v == arg(args[1])) =>
                {
                    store = Some(i)
                }
                Instruction::BlockArgument(_)
                | Instruction::Alias(_)
                | Instruction::Literal(Value::Bool(_) | Value::I64(_) | Value::Null) => (),
                _ => return Err(fail()),
            }
        }
        let (read, axis, reverse) = scan.ok_or_else(fail)?;
        let write = store.ok_or_else(fail)?;
        let plan = TileScan {
            block,
            axis,
            reverse,
        };
        let error =
            |e: airr_host_std::tensor::Error| Diagnostic::new("TileError", pos, e.to_string());
        if let Some(shape) = self.static_tile_shape(input) {
            let shape = shape.into_iter().map(|n| n as i64).collect::<Vec<_>>();
            plan.levels(&shape).map_err(error)?;
        }
        let images = plan.mlir().map_err(error)?;
        let op = crate::dialect::tile::checked(
            TensorOp::LaunchScan(axis, reverse, block[0], block[1], ordinal),
            &[self.steps[input].ty.clone()],
            pos,
        )?;
        let mut vc = Conditions::default();
        let [
            n,
            last,
            tail,
            b,
            lane,
            j,
            other,
            second,
            base,
            cols,
            capacity,
        ] = std::array::from_fn(|_| vc.fresh(Sort::Int));
        let mut operations = vec![];
        let mut prove = |id: usize, kind: &str, facts: &[V], goal: V| {
            let at = body.steps[id].pos;
            vc.push(at.line, at.column, kind, facts, &goal);
            operations.push(id);
        };
        // Apply to every nonempty level, with the grid and last-byte
        // checks from levels(). The other dimension is unchanged.
        for (a, w) in block.into_iter().enumerate() {
            let mut domain = vec![
                last.between(0, [i32::MAX - 1, 65534][a]),
                n.eqv(last.times(w).plus(&tail)),
                tail.between(1, w),
            ];
            let (q, r) = j.div_rem_positive(NonZeroU32::new(w as u32).unwrap());
            domain.push(j.index(&n));
            prove(
                write,
                "scan_axis_coverage",
                &domain,
                q.between(0, &last)
                    .and(r.index(&w.into()))
                    .and(q.times(w).plus(r).eqv(&j)),
            );
            domain.pop();
            domain.extend([b.between(0, &last), lane.index(&w.into())]);
            let i = b.times(w).plus(&lane);
            prove(
                read,
                "scan_lane_mask",
                &domain,
                i.lt(&n).eqv(b.lt(&last).or(lane.lt(&tail))),
            );
            domain.extend([
                other.between(0, &last),
                second.index(&w.into()),
                b.lt(&other).or(b.eqv(&other).and(lane.lt(&second))),
            ]);
            prove(
                write,
                "scan_unique_writer",
                &domain,
                i.lt(other.times(w).plus(&second)),
            );
        }
        let width = block[axis];
        let domain = [
            last.between(1, [i32::MAX - 1, 65534][axis]),
            n.eqv(last.times(width).plus(&tail)),
            tail.between(1, width),
            b.between(0, &last),
            j.index(&last),
        ];
        prove(read, "scan_level_shrinks", &domain, last.lt(&n));
        let boundary = j.plus(1).times(width);
        let sample = boundary.minus(usize::from(!reverse));
        prove(
            read,
            "scan_boundary_read",
            &domain,
            sample.index(&n).and(sample.between(0, i64::MAX)),
        );
        let parent = b.minus(usize::from(!reverse));
        let linked = if reverse {
            b.lt(&last)
        } else {
            V::from(0).lt(&b)
        };
        prove(
            read,
            "scan_parent_mask",
            &domain,
            parent
                .index(&last)
                .eqv(&linked)
                .and(parent.between(-1, &last)),
        );
        let mut with_parent = domain.to_vec();
        with_parent.push(parent.eqv(&j));
        let edge = if reverse {
            b.plus(1).times(width)
        } else {
            b.times(width).minus(1)
        };
        prove(read, "scan_adjacent_carry", &with_parent, sample.eqv(&edge));
        let byte = base.plus(&j).times(4);
        prove(
            write,
            "scan_dense_bytes",
            &[
                capacity.between(1, i64::MAX / 4),
                base.between(0, &capacity),
                base.plus(&cols).le(&capacity),
                j.index(&cols),
            ],
            byte.between(0, i64::MAX)
                .and(byte.plus(4).le(capacity.times(4))),
        );
        if self.project.cfg.vc_report {
            eprintln!(
                "rn.tile {name} whole-axis scan axis={axis} reverse={reverse} block={block:?}"
            );
        }
        let target = json!({
            "model":"tile-scan-v1","module":owner,"function":name,"position":pos,
            "device":{"launch":op,"input":input,"axis":axis,"reverse":reverse,"block":block,
                "parent":"grid[axis]-1","sample":sample,"carry":parent,
                "order":["local","collect","distribute"],"mlir_digest":images.map(|s|digest(s.as_bytes()))},
            "variables":{"length":n,"last":last,"tail":tail,"block":b,"lane":lane,"index":j,
                "other":other,"second":second,"row_base":base,"cols":cols,"capacity":capacity},
            "goal_operations":operations,"conditions":vc
        });
        let numeric = numeric(plan, axis, reverse, write);
        self.project.contracts.borrow_mut().check_device(
            self.project,
            name,
            pos,
            &vc,
            target,
            Some(&numeric),
        )?;
        Ok(op)
    }
}

// One induction step. CUDA chooses the association within a block.
// The boundary mask above decides whether to add the preceding carry.
fn numeric(plan: TileScan, axis: usize, reverse: bool, write: usize) -> Target {
    use Format::{F32, Mask};
    let [scan, merge] = plan.steps();
    let TileMath::Scan(a, rev) = scan.op else {
        unreachable!()
    };
    let TileMath::Add = merge.op else {
        unreachable!()
    };
    let op = |axis, reverse| Op::Scan {
        axis,
        reverse,
        width: plan.block[axis],
        extent: None,
    };
    let node = |operation, op, dtype, operands| Node {
        operation,
        op,
        dtype,
        operands,
    };
    // Map the merge image's local and parent arguments to term ids.
    let device = Formula {
        nodes: vec![
            node(0, Op::Input(0), F32, vec![]),
            node(1, op(a, rev), F32, scan.inputs.to_vec()),
            node(2, Op::Input(1), F32, vec![]),
            node(3, Op::Input(2), Mask, vec![]),
            node(
                4,
                Op::Add,
                F32,
                merge.inputs.iter().map(|&i| [1, 2][i]).collect(),
            ),
            node(5, Op::Select, F32, vec![3, 4, 1]),
        ],
        results: vec![5],
    };
    let reference = Formula {
        nodes: vec![
            node(0, Op::Input(2), Mask, vec![]),
            node(1, Op::Input(1), F32, vec![]),
            node(2, Op::Input(0), F32, vec![]),
            node(3, op(axis, reverse), F32, vec![2]),
            node(4, Op::Add, F32, vec![1, 3]),
            node(5, Op::Select, F32, vec![0, 4, 3]),
        ],
        results: vec![5],
    };
    Target {
        inputs: [(0, F32), (1, F32), (2, Mask)].into(),
        device,
        reference,
        stores: vec![(write, 1, F32)],
    }
}
