//! A uniform, single-block while loop over a two-slot pipeline. The verifier
//! checks one iteration with the usual access model. The projection is valid
//! only if the back edge restores the entry state, including the pending copy.
//! NVVM receives the original loop edges and scalar block arguments.
use super::*;
use airr_proof_ir::vc::{Conditions, Sort, V};
use serde::Serialize;

#[derive(Clone, Copy, Debug, Serialize)]
pub(super) struct Cycle {
    pub header: usize,
    pub latch: usize,
    pub exit: usize,
    condition: usize,
    counter: usize,
    bound: usize,
    pub increment: usize,
    slots: [usize; 2],
    prefetched: bool,
}

impl Cycle {
    pub fn projection(self, block: usize) -> Option<usize> {
        if block == self.header {
            Some(self.latch)
        } else if block == self.latch {
            Some(self.exit)
        } else {
            None
        }
    }

    pub fn prepare(body: &mut Checked, pos: Position) -> Result<Option<Self>, Diagnostic> {
        if !pipeline(body) {
            return Ok(None);
        }
        let Some(Terminator::Jump {
            to: header,
            args: initial,
        }) = &body.blocks[0].end
        else {
            return Ok(None);
        };
        let header = *header;
        let Some(Terminator::Branch {
            condition,
            yes: latch,
            no: exit,
        }) = body.blocks[header].end
        else {
            return Ok(None);
        };
        let Some(Terminator::Jump { to, args: next }) = &body.blocks[latch].end else {
            return Ok(None);
        };
        if *to != header {
            return Ok(None);
        }
        let fail = |why| Diagnostic::new("VerificationError", pos, why);
        let invalid = || {
            fail(
                "pipeline while requires a uniform i64 bound, zero initial counter and unit increment",
            )
        };
        // Mut arguments can make invariant shared pointers appear as loop
        // parameters. Fold only true self edges, never a swapped allocation.
        let mut keep = vec![];
        for (k, &param) in body.blocks[header].arguments.iter().enumerate() {
            if origin(&body.steps, next[k]) == param {
                body.steps[param].instruction = Instruction::Alias(initial[k]);
            } else {
                body.steps[param].instruction = Instruction::BlockArgument(keep.len());
                keep.push(k);
            }
        }
        let params = &mut body.blocks[header].arguments;
        *params = keep.iter().map(|&k| params[k]).collect();
        for b in [0, latch] {
            let Some(Terminator::Jump { args, .. }) = &mut body.blocks[b].end else {
                unreachable!()
            };
            *args = keep.iter().map(|&k| args[k]).collect();
        }
        let steps = &body.steps;
        let arg = |v| origin(steps, v);
        let Instruction::Apply(Operator::Lt, args) = &steps[arg(condition)].instruction else {
            return Err(invalid());
        };
        let (counter, bound) = (arg(args[0]), arg(args[1]));
        let Some(k) = body.blocks[header]
            .arguments
            .iter()
            .position(|&id| id == counter)
        else {
            return Err(invalid());
        };
        let edge = |b: usize| {
            let Some(Terminator::Jump { args, .. }) = &body.blocks[b].end else {
                unreachable!()
            };
            arg(args[k])
        };
        let increment = edge(latch);
        let Instruction::Apply(Operator::Add | Operator::Tensor(TensorOp::IndexAdd), args) =
            &steps[increment].instruction
        else {
            return Err(invalid());
        };
        if steps[bound].ty != Ty::I64
            || !body.blocks[0].arguments.contains(&bound)
            || !matches!(
                steps[edge(0)].instruction,
                Instruction::Literal(Value::I64(0))
            )
            || steps[increment].block != latch
            || arg(args[0]) != counter
            || !matches!(
                steps[arg(args[1])].instruction,
                Instruction::Literal(Value::I64(1))
            )
            || body.blocks[header]
                .arguments
                .iter()
                .any(|&v| v != counter && !matches!(steps[v].ty, Ty::RustNumber(RustNumber::F32)))
        {
            return Err(invalid());
        }
        let mut cycle = Self {
            header,
            latch,
            exit,
            condition,
            counter,
            bound,
            increment,
            slots: [0; 2],
            prefetched: false,
        };
        cycle.protocol(body).ok_or_else(||fail("pipeline loop must restore the two-slot queue, release both consumed slots and drain on exit"))?;
        body.steps[increment].proven_safe = true;
        Ok(Some(cycle))
    }

    fn protocol(&mut self, body: &Checked) -> Option<()> {
        #[derive(PartialEq, Eq)]
        enum Effect {
            Issue(usize),
            Commit,
            Wait(usize),
            Fence,
            Read(usize),
        }
        use Effect::*;
        use TensorOp::*;
        let mut slots = vec![];
        let mut warm = vec![];
        let mut steady = vec![];
        let mut drain = vec![];
        for (id, s) in body.steps.iter().enumerate() {
            let Instruction::Apply(Operator::Tensor(op), args) = &s.instruction else {
                continue;
            };
            let base = || origin(&body.steps, args[0]);
            let effect = match op {
                Shared(..) if s.block == 0 => {
                    slots.push(id);
                    continue;
                }
                Shared(..) | MBarrier(_) | MTest | MArrive | MWait | SyncWarp(_) => return None,
                CopyAsync if args.len() == 5 => Issue(base()),
                CopyAsync => return None,
                CommitGroup => Commit,
                WaitGroup(n) => Wait(*n),
                Barrier => Fence,
                SimtLoad if slots.contains(&base()) => Read(base()),
                SimtStore if slots.contains(&base()) => return None,
                SimtLoad | SimtStore if [0, self.header, self.latch].contains(&s.block) => {
                    return None;
                }
                _ => continue,
            };
            if s.block == 0 {
                warm.push(effect);
            } else if s.block == self.latch {
                steady.push(effect);
            } else if s.block == self.header {
                return None;
            } else {
                drain.push(effect);
            }
        }
        let [a, b]: [usize; 2] = slots.try_into().ok()?;
        self.slots = [a, b];
        // At the header either both buffers are free or A has a committed
        // group. The two paths return the same state after consuming A,B.
        if warm == [Issue(a), Commit]
            && steady
                == [
                    Issue(b),
                    Commit,
                    Wait(1),
                    Fence,
                    Read(a),
                    Fence,
                    Issue(a),
                    Commit,
                    Wait(1),
                    Fence,
                    Read(b),
                    Fence,
                ]
            && drain == [Wait(0), Fence, Read(a)]
        {
            self.prefetched = true;
        } else if !(warm.is_empty()
            && steady
                == [
                    Issue(a),
                    Commit,
                    Issue(b),
                    Commit,
                    Wait(1),
                    Fence,
                    Read(a),
                    Wait(0),
                    Fence,
                    Read(b),
                    Fence,
                ]
            && drain.is_empty())
        {
            return None;
        }
        Some(())
    }

    pub fn prove(&self, body: &Checked, vc: &mut Conditions, operations: &mut Vec<usize>) {
        let limit = vc.fresh(Sort::Int);
        let r = vc.fresh(Sort::Int);
        let range = [limit.between(i64::MIN, i64::MAX)];
        let bound = limit.lt(0).choose(&0.into(), &limit);
        let invariant = r.between(0, &bound);
        let step = [range[0].clone(), invariant.clone(), r.lt(&limit)];
        let exit = [range[0].clone(), invariant, r.lt(&limit).not()];
        let mut prove = |op: usize, kind: &str, facts: &[V], goal: V| {
            let pos = body.steps[op].pos;
            vc.push(
                pos.line,
                pos.column,
                &format!("{kind} op={op}"),
                facts,
                &goal,
            );
            operations.push(op);
        };
        prove(
            self.condition,
            "pipeline_entry",
            &range,
            bound.between(0, i64::MAX),
        );
        prove(
            self.increment,
            "pipeline_preservation",
            &step,
            r.plus(1).between(0, &bound).and(r.plus(1).le(i64::MAX)),
        );
        prove(
            self.increment,
            "pipeline_termination",
            &step,
            bound.minus(r.plus(1)).between(0, bound.minus(&r).minus(1)),
        );
        // Logical group counters are mathematical integers. Only the
        // trip counter r is materialized in device code.
        let released = r.times(2);
        let pending = i64::from(self.prefetched);
        let issued = released.plus(pending);
        for slot in 0..2 {
            let g = issued.plus(slot as i64);
            let free = if self.prefetched {
                released.plus(slot as i64)
            } else {
                released.clone()
            };
            let which = (slot + pending as usize) % 2;
            let generation = r.plus((slot as i64 + pending) / 2);
            prove(
                self.slots[which],
                "pipeline_free_slot",
                &step,
                g.minus(free)
                    .between(0, 1)
                    .and(g.eqv(generation.times(2).plus(which))),
            );
        }
        prove(
            self.condition,
            "pipeline_backedge",
            &step,
            issued.plus(2).minus(r.plus(1).times(2)).eqv(pending),
        );
        prove(
            self.condition,
            "pipeline_drain",
            &exit,
            r.eqv(&bound).and(issued.eqv(bound.times(2).plus(pending))),
        );
    }
}
