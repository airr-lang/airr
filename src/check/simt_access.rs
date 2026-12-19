//! Project the checked device CFG into an access map. IDs refer to the
//! original SSA steps (including the %p<ID> pointer in NVVM), never to
//! positions in a list of verification conditions.
use super::*;
use crate::modules::Project;
use airr_proof_ir::vc::{Conditions, Sort, V, digest};
use serde::Serialize;
use serde_json::json;
use std::num::NonZeroU32;
#[path = "simt_sync.rs"]
mod sync;

#[derive(Serialize)]
struct Site<'a> {
    operation: usize,
    file: &'a str,
    position: Position,
    block: usize,
    parameter: Option<usize>,
    base: usize,
    index: usize,
    store: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    zero_fill: bool,
    dtype: String,
    bytes: usize,
}

#[derive(Serialize)]
enum Exit {
    Return,
    Jump(usize),
    Branch {
        condition: usize,
        yes: usize,
        no: usize,
    },
}

#[derive(Serialize)]
pub(super) struct Model<'a> {
    launch: Position,
    capture: Option<Position>,
    node: Option<usize>,
    ordinal: i32,
    nvvm_digest: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) binding_digest: Option<String>,
    pub(super) grid_dim: Option<Vec<usize>>,
    pub(super) extents: Vec<Option<usize>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(super) sums: Vec<SumBound>,
    block_dim: Option<&'a [usize]>,
    signature: &'a SimtSignature,
    #[serde(skip_serializing_if = "Option::is_none")]
    cycle: Option<cycle::Cycle>,
    control: Vec<Exit>,
    accesses: Vec<Site<'a>>,
}

impl<'a> Model<'a> {
    pub(super) fn new(
        body: &'a Checked,
        signature: &'a SimtSignature,
        block_dim: Option<&'a [usize]>,
        launch: Position,
        ordinal: i32,
        mlir: &str,
        cycle: Option<cycle::Cycle>,
    ) -> Self {
        let steps = &body.steps;
        let params = &body.blocks[0].arguments;
        let mut accesses = Vec::new();
        for (operation, step) in steps.iter().enumerate() {
            let Instruction::Apply(
                Operator::Tensor(
                    op @ (TensorOp::SimtLoad | TensorOp::SimtStore | TensorOp::CopyAsync),
                ),
                args,
            ) = &step.instruction
            else {
                continue;
            };
            let copy = *op == TensorOp::CopyAsync;
            let item = if copy {
                steps[args[0]].ty.tensor_parts().unwrap().1
            } else {
                &steps[args.get(2).copied().unwrap_or(operation)].ty
            };
            let mut add = |pair: usize, store: bool, zero_fill: bool| {
                let base = origin(steps, args[pair]);
                accesses.push(Site {
                    operation,
                    file: &step.source,
                    position: step.pos,
                    block: step.block,
                    parameter: params.iter().position(|&id| id == base),
                    base,
                    index: origin(steps, args[pair + 1]),
                    store,
                    zero_fill,
                    dtype: format!("{item:?}"),
                    bytes: match item {
                        Ty::I64 => 8,
                        Ty::RustNumber(RustNumber::F32) => 4,
                        t if t.float16().is_some() => 2,
                        _ => unreachable!("checked SIMT element"),
                    },
                });
            };
            if copy {
                add(2, false, true);
            }
            add(0, *op != TensorOp::SimtLoad, false);
        }
        let control = body
            .blocks
            .iter()
            .enumerate()
            .map(|(index, b)| {
                if let Some(to) = cycle.and_then(|c| c.projection(index)) {
                    Exit::Jump(to)
                } else {
                    match b.end {
                        Some(Terminator::Return) => Exit::Return,
                        Some(Terminator::Jump { to, .. }) => Exit::Jump(to),
                        Some(Terminator::Branch { condition, yes, no }) => Exit::Branch {
                            condition: origin(steps, condition),
                            yes,
                            no,
                        },
                        _ => unreachable!("verified SIMT CFG"),
                    }
                }
            })
            .collect();
        Self {
            launch,
            capture: None,
            node: None,
            ordinal,
            nvvm_digest: digest(mlir.as_bytes()),
            binding_digest: None,
            grid_dim: None,
            extents: Vec::new(),
            sums: Vec::new(),
            block_dim,
            signature,
            cycle,
            control,
            accesses,
        }
    }

    pub(super) fn captured(&mut self, at: Position, ordinal: i32, node: usize) {
        self.capture = Some(at);
        self.ordinal = ordinal;
        self.node = Some(node);
    }

    fn report(&self, name: &str) {
        let dim = self
            .block_dim
            .map_or_else(|| "dynamic".into(), |d| format!("{d:?}"));
        eprintln!(
            "SIMT {name} launch={}:{} block_dim={dim} extent_args={:?} index_bits=64 grid_dim={} extents=[{}]",
            self.launch.line,
            self.launch.column,
            self.signature.extents,
            self.grid_dim
                .as_ref()
                .map_or_else(|| "dynamic".into(), |g| format!("{g:?}")),
            self.extents
                .iter()
                .map(|n| n.map_or_else(|| "dynamic".into(), |n| n.to_string()))
                .collect::<Vec<_>>()
                .join(", ")
        );
        if let (Some(site), Some(node)) = (self.capture, self.node) {
            eprintln!("  capture={}:{} node={node}", site.line, site.column);
        }
        for (block, exit) in self.control.iter().enumerate() {
            match exit {
                Exit::Branch { condition, yes, no } => {
                    eprintln!("  block={block} guard={condition} yes={yes} no={no}")
                }
                Exit::Jump(to) => eprintln!("  block={block} jump={to}"),
                Exit::Return => (),
            }
        }
        for site in &self.accesses {
            let action = if site.store { "write" } else { "read" };
            let target = site
                .parameter
                .map_or_else(|| format!("shared={}", site.base), |p| format!("arg={p}"));
            eprintln!(
                "  op={} {action} {target} bytes={} index={} block={} at {}:{}:{} dtype={}",
                site.operation,
                site.bytes,
                site.index,
                site.block,
                site.file,
                site.position.line,
                site.position.column,
                site.dtype
            );
        }
    }

    pub(super) fn check(
        &self,
        project: &Project<'_>,
        body: &Checked,
        owner: usize,
        name: &str,
        numeric: Option<&airr_proof_ir::vc::gpu::Target>,
    ) -> Result<(), Diagnostic> {
        let cfg = &project.cfg;
        if cfg.vc_report {
            self.report(name);
        }
        let Some((width, paths, mut schedule)) = self.linear_paths(body) else {
            let why = format!(
                "SIMT {name}: access certificates require a fixed-width 1D element kernel with only global index guards"
            );
            if pipeline(body)
                || numeric.is_some()
                || self.capture.is_some()
                || cfg.vc_input.is_some()
                || cfg.vc_output.is_some()
                || cfg.vc != crate::cfg::VcMode::Z3WithoutNative
            {
                return Err(Diagnostic::new("VerificationError", self.launch, why));
            }
            eprintln!("{why} (structural checks only)");
            return Ok(());
        };
        let mut vc = Conditions::default();
        let mut operations = Vec::new();
        if let Some(cycle) = self.cycle {
            cycle.prove(body, &mut vc, &mut operations);
        }
        // These symbolic inputs stand for the runtime checks in Grid::prefix,
        // grid() and Bindings::check. The theorem covers all admissible n and G.
        let grid = vc.fresh(Sort::Int);
        let n = vc.fresh(Sort::Int);
        let block = vc.fresh(Sort::Int);
        let lane = vc.fresh(Sort::Int);
        let other_block = vc.fresh(Sort::Int);
        let other_lane = vc.fresh(Sort::Int);
        let element = vc.fresh(Sort::Int);
        let w = i64::from(width.get());
        let index = block.times(w).plus(&lane);
        let other = other_block.times(w).plus(&other_lane);
        let host = [
            grid.between(0, i64::from(i32::MAX)),
            n.between(0, grid.times(w)),
        ];
        let thread = [block.index(&grid), lane.index(&w.into())];
        let mut capacities = std::collections::BTreeMap::new();
        for site in self.accesses.iter().filter(|s| s.parameter.is_some()) {
            let param = site.parameter.expect("checked global access");
            let capacity = capacities
                .entry(param)
                .or_insert_with(|| vc.fresh(Sort::Int));
            let bytes = site.bytes;
            let path = |i: &V| match (paths[0][site.block], paths[1][site.block]) {
                (false, true) => i.lt(&n),
                (true, false) => i.lt(&n).not(),
                (a, _) => V::boolean(a),
            };
            let mut prove = |property: &str, facts: &[V], goal: V| {
                let pos = site.position;
                let kind = format!("{property} op={} arg={param}", site.operation);
                vc.push(pos.line, pos.column, &kind, facts, &goal);
                operations.push(site.operation);
            };
            let mut facts = host.to_vec();
            facts.extend(thread.iter().cloned());
            // The multiply and add precede the guard, including on tail lanes.
            prove(
                "index_fits",
                &facts,
                block
                    .times(w)
                    .between(0, i64::MAX)
                    .and(index.between(0, i64::MAX)),
            );
            facts.push(path(&index));
            if site.zero_fill {
                if let Instruction::Apply(_, args) = &body.steps[site.operation].instruction
                    && args.len() == 7
                {
                    let full = block.plus(1).times(w).le(&n);
                    let block_bytes = V::from(w).times(bytes);
                    let aligned = block.times(w * bytes as i64 / 16).times(16);
                    // Both base pointers are checked at execution. The
                    // offset of any full block preserves their alignment.
                    let offset = block.times(w).times(bytes);
                    prove(
                        "bulk_range",
                        &facts,
                        full.implies(
                            offset
                                .eqv(aligned)
                                .and(offset.plus(&block_bytes).le(n.times(bytes))),
                        ),
                    );
                    let tx = full.choose(&block_bytes, &0.into());
                    prove("bulk_tail_no_tx", &facts, full.not().implies(tx.eqv(0)));
                }
                let valid = index.lt(&n);
                let read_bytes = valid.choose(&bytes.into(), &0.into());
                prove(
                    "copy_tail_zero",
                    &facts,
                    valid.not().implies(read_bytes.eqv(0)),
                );
                facts.push(valid);
            }
            prove("no_oob_idx", &facts, index.index(&n));
            if self.signature.views.contains(&param) {
                // A zero-stride read can have many more logical elements
                // than physical slots. Check the mapped interval instead.
                super::super::tensor_view::physical(
                    &mut vc,
                    site.position,
                    bytes,
                    capacity,
                    &format!("op={} arg={param}", site.operation),
                );
                operations.push(site.operation);
                continue;
            }
            facts.push(capacity.between(n.times(bytes), i64::MAX));
            let start = index.times(bytes);
            prove(
                "no_oob_bytes",
                &facts,
                start
                    .between(0, i64::MAX)
                    .and(start.plus(bytes).le(&*capacity)),
            );
            if site.store {
                // Check an arbitrary ordered pair. Exchanging the two covers
                // the reverse order. Outputs are fresh distinct allocations.
                facts.extend([
                    other_block.index(&grid),
                    other_lane.index(&w.into()),
                    path(&other),
                    block
                        .lt(&other_block)
                        .or(block.eqv(&other_block).and(lane.lt(&other_lane))),
                ]);
                prove(
                    "disjoint_writes",
                    &facts,
                    start.plus(bytes).le(other.times(bytes)),
                );
                // Produce a concrete writer, without assuming that one exists.
                let (b, t) = element.div_rem_positive(width);
                let i = b.times(w).plus(&t);
                let mut live = host.to_vec();
                live.push(element.index(&n));
                prove(
                    "writes_all_elems",
                    &live,
                    b.index(&grid)
                        .and(t.index(&w.into()))
                        .and(i.eqv(&element))
                        .and(path(&i)),
                );
            }
        }
        if !schedule.empty() {
            if cfg.vc_report {
                schedule.report(name);
            }
            schedule.prove(
                body,
                &mut vc,
                &mut operations,
                sync::Block {
                    width: w,
                    grid: &grid,
                    n: &n,
                    block: &block,
                    lane: &lane,
                    other: &other_lane,
                    slot: &element,
                },
            )?;
        }
        let target = if cfg.vc_trace || cfg.vc_output.is_some() || cfg.vc_input.is_some()
            || cfg.read_request.is_some() {
            let mut target = json!({"model":"simt-dense-1d-v1", "module":owner, "function":name, "position":self.launch, "device":self,
                "index_bits":64, "variables": {"grid":grid,"extent":n,"block":block,"lane":lane,
                "other_block":other_block,"other_lane":other_lane,"element":element,"capacity_bytes":capacities},
                "goal_operations":operations, "conditions":vc});
            if !schedule.empty() {
                target["model"] = json!("simt-shared-1d-v1");
                target["device"]["schedule"] = json!(schedule);
            }
            if !self.signature.views.is_empty() {
                target["model"] = json!("simt-view-1d-v1");
            }
            target
        } else {
            serde_json::Value::Null
        };
        project.contracts.borrow_mut().check_device(
            project,
            name,
            self.launch,
            &vc,
            target,
            numeric,
        )
    }

    // Follow the checked acyclic CFG once for each possible guard result.
    // Unknown predicates, warp exchange and grouped stores need other models.
    fn linear_paths(&self, body: &Checked) -> Option<(NonZeroU32, [Vec<bool>; 2], sync::Schedule)> {
        let [width] = self.block_dim? else {
            return None;
        };
        let width = NonZeroU32::new(u32::try_from(*width).ok()?)?;
        let [extent] = self.signature.extents.as_slice() else {
            return None;
        };
        let limit = body.blocks[0].arguments[*extent];
        let global = |id| {
            coordinate(&body.steps, id, TensorOp::GlobalIdx(0))
                || global_sum(
                    &body.steps,
                    &body.steps[origin(&body.steps, id)].instruction,
                    0,
                )
        };
        if width.get() > 1024
            || self.signature.block_width != width.get() as usize
            || self.accesses.is_empty()
            || self
                .signature
                .domains
                .iter()
                .any(|d| *d != SimtDomain::Element)
            || self
                .accesses
                .iter()
                .any(|s| s.parameter.is_some() && !global(s.index))
            || self.signature.outputs.iter().any(|&p| {
                self.accesses
                    .iter()
                    .filter(|s| s.store && s.parameter == Some(p))
                    .count()
                    != 1
            })
        {
            return None;
        }
        let mut paths = [
            vec![false; self.control.len()],
            vec![false; self.control.len()],
        ];
        for (active, path) in paths.iter_mut().enumerate() {
            let mut block = 0;
            loop {
                path[block] = true;
                block = match self.control[block] {
                    Exit::Return => break,
                    Exit::Jump(to) => to,
                    Exit::Branch { condition, yes, no } => {
                        let Instruction::Apply(Operator::Lt, args) =
                            &body.steps[condition].instruction
                        else {
                            return None;
                        };
                        if !global(args[0]) || origin(&body.steps, args[1]) != limit {
                            return None;
                        }
                        if active == 1 { yes } else { no }
                    }
                };
            }
        }
        let schedule = if self.signature.check_overflow || self.sums.iter().any(|s| s.block) {
            // These certificates cover the user's global buffers. Every lane
            // executes the same sums. Private reduction scratch and the atomic
            // error flag belong to the collective implementation. Never skip
            // schedule checking for explicit shared storage or other protocols.
            if self.sums.is_empty()
                || self.capture.is_some()
                || self.cycle.is_some()
                || self.accesses.iter().any(|a| a.parameter.is_none())
                || self.signature.check_overflow != self.sums.iter().any(|s| s.bits == 128)
                || !body.steps.iter().enumerate().all(|(id, step)| {
                    use TensorOp::*;
                    match &step.instruction {
                        Instruction::Apply(Operator::Tensor(BlockSum | WarpSum), _) => {
                            paths.iter().all(|p| p[step.block])
                                && self.sums.iter().any(|s| s.operation == id)
                        }
                        Instruction::Apply(
                            Operator::Tensor(
                                GlobalIdx(0) | ThreadIdx(0) | LaneId | WarpId | WarpSize
                                | BlockIdx(0) | BlockDim(0) | SimtLoad | SimtStore,
                            ),
                            _,
                        ) => true,
                        Instruction::Apply(Operator::Tensor(_), _) => false,
                        _ => true,
                    }
                })
            {
                return None;
            }
            sync::Schedule::default()
        } else {
            sync::Schedule::new(self, body, limit, width.get() as usize)?
        };
        Some((width, paths, schedule))
    }
}
