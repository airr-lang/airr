//! Symbolic two-axis coverage for a dense, equal-shape pointwise launch.
//! The runtime checks rank, every shape, grid and dense byte capacity at
//! each submission. This proof uses only the resulting linear inequalities.
use super::*;
use airr_proof_ir::vc::{Conditions, Sort, V, digest};
use std::num::NonZeroU32;

pub(super) struct Entry<'a> {
    pub launch: Launch<'a>,
    pub body: &'a Checked,
    pub block: [usize; 2],
    pub reads: &'a [Read],
    pub write: usize,
}

impl Entry<'_> {
    pub fn verify(
        self,
        project: &crate::modules::Project<'_>,
        graph: &TileProgram,
        source: &[Source],
        root: ValueId,
    ) -> Result<(), Diagnostic> {
        let Self {
            launch,
            body,
            block,
            reads,
            write,
        } = self;
        let Launch {
            owner,
            name,
            pos,
            ordinal,
            rng_key,
            limit,
            ..
        } = launch;
        let fail =
            |e: airr_host_std::tensor::Error| Diagnostic::new("TileError", pos, e.to_string());
        let nodes = graph.steps();
        let expr = airr_host_std::tensor::TileExpr {
            nodes: &nodes,
            result: graph.output,
            indices: &[],
        };
        let types = expr.dense_types(reads.len(), block).map_err(fail)?;
        let mlir = expr.dense_mlir(reads.len(), block).map_err(fail)?;
        let numeric = formula(graph, source, &types, None, reads.len(), write, root);
        let mut vc = Conditions::default();
        let mut pair = || [vc.fresh(Sort::Int), vc.fresh(Sort::Int)];
        let shape = pair();
        let grid = pair();
        let blocks = pair();
        let lanes = pair();
        let other = pair();
        let element = pair();
        let row_base = pair();
        let capacity = vc.fresh(Sort::Int);
        let control = matrix::Control::new(&mut vc, Some(&numeric));
        let mut operations = vec![];
        let mut prove = |op: usize, kind: &str, facts: &[V], goal: V| {
            let at = body.steps[op].pos;
            vc.push(at.line, at.column, kind, facts, &goal);
            operations.push(op);
        };
        control.prove(&blocks, &other, write, &mut prove);
        let mut domain = vec![];
        let coords: [V; 2] = std::array::from_fn(|a| {
            let w = block[a];
            let n = &shape[a];
            let g = &grid[a];
            let b = &blocks[a];
            let t = &lanes[a];
            let e = &element[a];
            let live = [
                g.between(1, [i32::MAX, 65535][a]),
                n.between(g.minus(1).times(w).plus(1), g.times(w)),
            ];
            let i = b.times(w).plus(t);
            let mut active = live.to_vec();
            active.extend([b.index(g), t.index(&w.into())]);
            prove(write, "dense_coordinate", &active, i.between(0, i64::MAX));
            if nodes.iter().any(|node| node.op == TileMath::Coord(a)) {
                let mut exact = active.clone();
                exact.extend([n.le(1 << 24), i.lt(n)]);
                prove(
                    write,
                    "dense_coordinate_exact",
                    &exact,
                    i.between(0, 1 << 24),
                );
            }
            if nodes
                .iter()
                .any(|node| node.op.fold().is_some_and(|(_, axis)| axis == a))
            {
                let remaining = n.minus(b.times(w));
                prove(
                    write,
                    "dense_fold_positive",
                    &active,
                    remaining.between(1, i64::MAX),
                );
                let mut tail = active.clone();
                tail.push(remaining.lt(w));
                prove(write, "dense_fold_divisor", &tail, remaining.between(1, w));
                // After log2(span) tree levels, ceil(remaining/span)
                // subtrees are live, capped by the physical block width.
                for level in 0..w.ilog2() {
                    let span = 1usize << level;
                    let first = t.times(span * 2).plus(span);
                    let (count, _) = remaining
                        .plus(span - 1)
                        .div_rem_positive(NonZeroU32::new(span as u32).unwrap());
                    let mut pair = active.clone();
                    pair.push(t.lt(w / (2 * span)));
                    prove(
                        write,
                        "dense_fold_right_child",
                        &pair,
                        first
                            .index(&w.into())
                            .and(first.lt(&remaining).eqv(t.times(2).plus(1).lt(count))),
                    );
                }
            }
            let (q, r) = e.div_rem_positive(NonZeroU32::new(w as u32).unwrap());
            let mut access = live.to_vec();
            access.push(e.index(n));
            prove(
                write,
                "dense_coverage",
                &access,
                q.index(g)
                    .and(r.index(&w.into()))
                    .and(q.times(w).plus(&r).eqv(e)),
            );
            let alternate = &other[a];
            let mut collision = active.clone();
            collision.extend([
                alternate.index(g),
                i.between(alternate.times(w), alternate.times(w).plus(w - 1)),
            ]);
            prove(
                write,
                "dense_unique_writer",
                &collision,
                b.eqv(alternate).and(i.minus(alternate.times(w)).eqv(t)),
            );
            domain.extend(active);
            i
        });
        let mask = coords[0].lt(&shape[0]).and(coords[1].lt(&shape[1]));
        let mut active = domain.clone();
        active.push(mask.clone());
        prove(
            write,
            "dense_active_coordinates",
            &active,
            coords[0].index(&shape[0]).and(coords[1].index(&shape[1])),
        );
        // A checked row-major allocation consists of disjoint rows of
        // exactly cols elements. Abstract the variable product row*cols.
        let base = &row_base[0];
        let cols = &shape[1];
        let offset = base.plus(&coords[1]).times(4);
        active.extend([
            V::from(0).le(base),
            base.plus(cols).le(&capacity),
            capacity.between(1, i64::MAX / 4),
        ]);
        for op in reads.iter().map(|r| r.at).chain([write]) {
            prove(
                op,
                "dense_byte_range",
                &active,
                offset
                    .between(0, i64::MAX)
                    .and(offset.plus(4).le(capacity.times(4))),
            );
        }
        domain.extend([mask.not(), capacity.between(1, i64::MAX / 4)]);
        prove(
            write,
            "dense_masked_base",
            &domain,
            V::from(4).le(capacity.times(4)),
        );
        let next_base = &row_base[1];
        let next_col = &other[1];
        active.extend([
            next_col.index(cols),
            base.plus(cols)
                .le(next_base)
                .or(base.eqv(next_base).and(coords[1].lt(next_col))),
        ]);
        prove(
            write,
            "dense_disjoint_writes",
            &active,
            offset.plus(4).le(next_base.plus(next_col).times(4)),
        );
        if project.cfg.vc_report {
            eprintln!(
                "rn.tile {name} reads={} ops={} dynamic dense block={block:?}",
                reads.len(),
                nodes.len()
            );
        }
        let target = if project.cfg.vc_trace
            || project.cfg.vc_output.is_some()
            || project.cfg.vc_input.is_some()
        {
            json!({"model":"tile-dense-v1","module":owner,"function":name,"position":pos,
                "device":{"ordinal":ordinal,"block":block,"shape_from":"input[0]","layout":"dense_row_major","equal_shapes":true,
                "reads":reads.iter().enumerate().map(|(i,r)|json!({"argument":r.slot,"operation":r.at,"token":[i,i+1],"padding":r.fill})).collect::<Vec<_>>(),
                "write":write,"token":reads.len(),"graph":graph,"mlir_digest":digest(mlir.as_bytes()),
                "rng_key":rng_key.map(|id|(id,airr_host_std::tensor::rng::REPLAY_VERSION)),
                "limit":limit.map(|id|(id,-(1i64<<24),1i64<<24))},
                "variables":{"shape":shape,"grid":grid,"blocks":blocks,"lanes":lanes,"element":element,"other":other,"row_base":row_base,"capacity":capacity,
                "iteration":control.iteration,"limit":control.parameter},
                "goal_operations":operations,"conditions":vc})
        } else {
            serde_json::Value::Null
        };
        project
            .contracts
            .borrow_mut()
            .check_device(project, name, pos, &vc, target, Some(&numeric))
    }
}
