//! Input lanes have unique owners. Casting preserves those owners,
//! but many owners can target one bin. At device scope, an exact f32
//! increment or a signed integer maximum is independent of arrival order.
use super::{matrix::origin, *};
use crate::check::Checked;
use airr_host_std::tensor::TileVector;
use airr_proof_ir::vc::{Conditions, Sort, V, digest};
use serde_json::json;
use std::num::NonZeroU32;

impl Compiler<'_, '_> {
    pub(super) fn vector_launch(
        &self,
        body: &Checked,
        input: usize,
        plan: TileVector,
        bin_arg: Option<usize>,
        pointwise::Launch {
            owner,
            name,
            pos,
            ordinal,
            ..
        }: pointwise::Launch<'_>,
    ) -> Result<TensorOp, Diagnostic> {
        use crate::value::TileBins;
        let size = |n| match bin_arg {
            None => TileBins::Fixed(n),
            Some(_) => TileBins::Runtime,
        };
        let (source, launch, message, kind) = match plan {
            TileVector::Histogram { bins, width } => (
                TensorOp::TileHistogram,
                TensorOp::LaunchHistogram(size(bins), width, ordinal),
                "store one tile.histogram of the original i64 vector",
                "histogram",
            ),
            TileVector::LastIndex { bins, width } => (
                TensorOp::TileLastIndex,
                TensorOp::LaunchLastIndex(size(bins), width, ordinal),
                "store one tile.last_index of the original i64 vector",
                "last_index",
            ),
            TileVector::Indices { width } => (
                TensorOp::TileIndices,
                TensorOp::LaunchIndices(width, ordinal),
                "store one tile.indices of the original f32 vector",
                "indices",
            ),
        };
        let fail = || Diagnostic::new("TileError", pos, message);
        let mut read = None;
        let mut store = None;
        let arg = |v| origin(&body.steps, v);
        for (i, s) in body.steps.iter().enumerate() {
            match &s.instruction {
                Instruction::Apply(Operator::Tensor(op), args)
                    if op == &source
                        && read.is_none()
                        && arg(args[0]) == body.blocks[0].arguments[0] =>
                {
                    read = Some(i)
                }
                Instruction::Apply(Operator::Tensor(TensorOp::TileStore), args)
                    if store.is_none()
                        && arg(args[0]) == body.blocks[0].arguments[1]
                        && read == Some(arg(args[1])) =>
                {
                    store = Some(i)
                }
                Instruction::BlockArgument(_)
                | Instruction::Alias(_)
                | Instruction::Literal(Value::Null) => (),
                _ => return Err(fail()),
            }
        }
        let read = read.ok_or_else(fail)?;
        let write = store.ok_or_else(fail)?;
        let error =
            |e: airr_host_std::tensor::Error| Diagnostic::new("TileError", pos, e.to_string());
        if let Some(shape) = self.static_tile_shape(input) {
            let shape = shape.into_iter().map(|n| n as i64).collect::<Vec<_>>();
            plan.grid(&shape).map_err(error)?;
        }
        let width = plan.width();
        let ir = plan.mlir().map_err(error)?;
        let types = std::iter::once(input)
            .chain(bin_arg)
            .map(|id| self.steps[id].ty.clone())
            .collect::<Vec<_>>();
        let op = crate::dialect::tile::checked(launch, &types, pos)?;
        let mut vc = Conditions::default();
        let [n, blocks, b, lane, j, other, second, id, prior, count] =
            std::array::from_fn(|_| vc.fresh(Sort::Int));
        let runtime_bins = bin_arg.map(|_| vc.fresh(Sort::Int));
        let mut operations = vec![];
        let mut prove = |i: usize, kind: &str, facts: &[V], goal: V| {
            let at = body.steps[i].pos;
            vc.push(at.line, at.column, kind, facts, &goal);
            operations.push(i);
        };
        let domain = [
            n.between(1, plan.max_records()),
            n.between(blocks.minus(1).times(width).plus(1), blocks.times(width)),
            b.index(&blocks),
            lane.index(&width.into()),
        ];
        let i = b.times(width).plus(&lane);
        let (q, r) = j.div_rem_positive(NonZeroU32::new(width as u32).unwrap());
        let mut active = domain.to_vec();
        active.push(j.index(&n));
        prove(
            read,
            &format!("{kind}_coverage"),
            &active,
            q.index(&blocks)
                .and(r.index(&width.into()))
                .and(q.times(width).plus(r).eqv(&j)),
        );
        active.pop();
        active.extend([
            other.index(&blocks),
            second.index(&width.into()),
            b.lt(&other).or(b.eqv(&other).and(lane.lt(&second))),
        ]);
        prove(
            read,
            &format!("{kind}_unique_source"),
            &active,
            i.lt(other.times(width).plus(&second)),
        );
        let mut live = domain.to_vec();
        live.push(i.lt(&n));
        let mut device = json!({"launch":op,"input":input,"length_max":plan.max_records(),"mlir_digest":digest(ir.as_bytes())});
        if let TileVector::Histogram { bins, .. } | TileVector::LastIndex { bins, .. } = plan {
            let bytes = if matches!(plan, TileVector::LastIndex { .. }) {
                8usize
            } else {
                4
            };
            prove(
                read,
                &format!("{kind}_id_bytes"),
                &live,
                i.times(8)
                    .between(0, i64::MAX)
                    .and(i.plus(1).times(8).le(n.times(8))),
            );
            let limit = i64::MAX / bytes as i64;
            let bins_value = runtime_bins.unwrap_or_else(|| bins.into());
            let checked = bins_value.between(0, limit);
            let in_range = id.index(&bins_value);
            device["bins"] = json!({"argument":bin_arg,"value":bins_value,"max":limit});
            let bins = bin_arg.map_or_else(|| bins.to_string(), |_| "runtime".to_owned());
            prove(
                write,
                &format!("{kind}_counter_bytes"),
                &[checked.clone(), in_range.clone()],
                id.times(bytes)
                    .between(0, i64::MAX)
                    .and(id.plus(1).times(bytes).le(bins_value.times(bytes)))
                    .and(bins_value.times(bytes).le(i64::MAX)),
            );
            prove(
                write,
                &format!("{kind}_invalid_skipped"),
                &[checked, id.lt(0).or(bins_value.le(&id))],
                in_range.not(),
            );
            if matches!(plan, TileVector::LastIndex { .. }) {
                // In any serialization the maximum so far is -1 or a live source
                // position. The arrival of a smaller index cannot undo a write.
                let mut update = live.clone();
                update.extend([prior.between(-1, n.minus(1)), prior.le(&i)]);
                prove(
                    write,
                    "last_index_advance",
                    &update,
                    i.index(&n).and(prior.le(&i)),
                );
                update.pop();
                update.push(i.lt(&prior));
                prove(
                    write,
                    "last_index_retain",
                    &update,
                    prior.index(&n).and(i.lt(&prior)),
                );
                prove(write, "last_index_empty", &live, V::from(-1).lt(&i));
                device["initial"] = json!(-1);
                device["atomic"] = json!({"scope":"device","ordering":"relaxed","mode":"max","value":"source_index","invalid":"skip"});
                if self.project.cfg.vc_report {
                    eprintln!("rn.tile {name} atomic last_index bins={bins} width={width}");
                }
            } else {
                // prior counts the preceding source records in any serialization,
                // including records that did not increment this particular bin.
                prove(
                    write,
                    "histogram_exact_increment",
                    &[
                        n.between(1, 1 << 24),
                        prior.index(&n),
                        count.between(0, &prior),
                    ],
                    count.plus(1).between(1, 1 << 24).and(count.plus(1).le(&n)),
                );
                if self.project.cfg.vc_report {
                    eprintln!("rn.tile {name} atomic histogram bins={bins} width={width}");
                }
                device["initial"] = json!("stream_zero");
                device["atomic"] = json!({"scope":"device","ordering":"relaxed","mode":"addf","increment":1,"invalid":"skip"});
            }
        } else {
            for (at, kind, bytes) in [
                (read, "indices_source_bytes", 4),
                (write, "indices_destination_bytes", 8),
            ] {
                prove(
                    at,
                    kind,
                    &live,
                    i.times(bytes)
                        .between(0, i64::MAX)
                        .and(i.plus(1).times(bytes).le(n.times(bytes))),
                );
            }
            // Only a finite, nonnegative, integral f32 below 2^24
            // reaches ftoi unchanged. All other inputs first become -1.
            prove(
                write,
                "indices_signed_range",
                &[id.eqv(-1).or(id.index(&(1 << 24).into()))],
                id.between(-1, (1 << 24) - 1),
            );
            device["conversion"] =
                json!({"from":"f32","to":"i64","integral":true,"min":0,"end":1<<24,"invalid":-1});
            if self.project.cfg.vc_report {
                eprintln!("rn.tile {name} index conversion width={width}");
            }
        }
        let target = json!({
            "model":format!("tile-{kind}-v1"),"module":owner,"function":name,"position":pos,"device":device,
            "variables":{"records":n,"blocks":blocks,"block":b,"lane":lane,"index":j,"other":other,"second":second,
            "id":id,"prior":prior,"count":count},
            "goal_operations":operations,"conditions":vc
        });
        self.project.contracts.borrow_mut().check_device(
            self.project,
            name,
            pos,
            &vc,
            target,
            None,
        )?;
        Ok(op)
    }
}
