//! Block-uniform choices are shared by all physical threads. A thread or
//! memory dependent choice must remain independent for each participant.
use super::*;

pub(super) type Edge = (usize, Option<(usize, bool)>);

// Compute the decisions governing one site in reverse topological order.
// Equal successors reconverge before reaching the site. IDs 0 and 1 mean
// never and always. Higher IDs identify the deciding branch.
fn decisions(target: usize, order: &[usize], edges: &[Vec<Edge>]) -> Vec<usize> {
    let mut visit = vec![0; edges.len()];
    let mut controls = Vec::new();
    for &b in order.iter().rev() {
        visit[b] = if b == target {
            1
        } else {
            match edges[b].as_slice() {
                [] => 0,
                [(to, _)] => visit[*to],
                [(yes, Some((cond, _))), (no, _)] if visit[*yes] != visit[*no] => {
                    controls.push(*cond);
                    b + 2
                }
                [(yes, _), _] => visit[*yes],
                _ => unreachable!("checked SIMT terminator"),
            }
        };
    }
    controls
}

fn uniform_values(body: &Checked, order: &[usize], edges: &[Vec<Edge>]) -> Vec<bool> {
    use Operator::*;
    use TensorOp::*;
    let steps = &body.steps;
    let mut ids = vec![vec![]; body.blocks.len()];
    for (id, step) in steps.iter().enumerate() {
        ids[step.block].push(id);
    }
    let mut uniform = vec![false; steps.len()];
    let mut incoming = vec![Vec::<(usize, usize)>::new(); steps.len()];
    for &b in order {
        for &id in &ids[b] {
            let step = &steps[id];
            uniform[id] = match &step.instruction {
                Instruction::Literal(_) => true,
                Instruction::Alias(v) => uniform[*v],
                Instruction::BlockArgument(_) if b == 0 => step.ty.tensor_parts().is_none(),
                // A choice between two constants may still vary by thread.
                // All incoming values must be uniform, and either identical
                // or selected by a block-uniform predecessor.
                Instruction::BlockArgument(_) => {
                    let sources = &incoming[id];
                    sources.first().is_some_and(|&(_, first)| {
                        sources.iter().all(|&(_, v)| uniform[v])
                            && (sources.iter().all(|&(_, v)| v == first)
                                || sources.iter().all(|&(from, _)| {
                                    decisions(from, order, edges)
                                        .iter()
                                        .all(|&cond| uniform[cond])
                                }))
                    })
                }
                Instruction::Apply(
                    Tensor(BlockIdx(_) | BlockDim(_) | WarpSize | BlockSum | BlockBroadcast(_)),
                    _,
                ) => true,
                Instruction::Apply(
                    Eq
                    | Ne
                    | Lt
                    | Le
                    | Gt
                    | Ge
                    | Operator::Add
                    | Sub
                    | Mul
                    | WrappingAdd
                    | WrappingSub
                    | WrappingMul
                    | Tensor(SimtMin | IndexAdd | IndexSub | IndexMul),
                    args,
                ) => args.iter().all(|&v| uniform[v]),
                _ => false,
            };
        }
        if let Some(Terminator::Jump { to, args }) = &body.blocks[b].end {
            for (&arg, &param) in args.iter().zip(&body.blocks[*to].arguments) {
                incoming[param].push((b, origin(steps, arg)));
            }
        }
    }
    uniform
}

pub(super) struct Control {
    // The branch that can separate participants. Even when all threads
    // agree, the lane verifier checks sources, masks and output writers.
    pub divergence: Vec<Option<usize>>,
    split: Vec<bool>,
}

pub(super) struct Schedule {
    pub order: Vec<usize>,
    pub live: Vec<bool>,
    pub choices: Vec<Option<bool>>,
}

impl Control {
    pub fn new(
        body: &Checked,
        order: &[usize],
        edges: &[Vec<Edge>],
        collectives: &[(usize, &TensorOp)],
        shared: bool,
    ) -> Self {
        use TensorOp::*;
        if collectives.is_empty() {
            return Self {
                divergence: vec![],
                split: vec![false; body.steps.len()],
            };
        }
        let uniform = uniform_values(body, order, edges);
        let mut split = vec![false; uniform.len()];
        let mut divergence = Vec::with_capacity(collectives.len());
        for &(id, op) in collectives {
            let controls = decisions(body.steps[id].block, order, edges);
            let divergent = controls.iter().rev().copied().find(|&c| !uniform[c]);
            // A skipped barrier cannot order a shared read. A masked
            // exchange inside a uniform branch must also check its lane
            // subset separately from the path where no warp calls it.
            if shared && matches!(op, Barrier | SyncWarp(_))
                || divergent.is_some()
                    && matches!(
                        op,
                        ShuffleXor(..)
                            | ShuffleUp(..)
                            | ShuffleDown(..)
                            | WarpBroadcast(..)
                            | SyncWarp(_)
                    )
            {
                for cond in controls {
                    if uniform[cond] {
                        split[origin(&body.steps, cond)] = true;
                    }
                }
            }
            divergence.push(divergent);
        }
        Self { divergence, split }
    }

    // Enumerate only reachable choices. A reused condition has one value
    // throughout the block, including after control flow reconverges.
    pub fn schedules<'a>(
        &'a self,
        steps: &'a [Step],
        order: &'a [usize],
        edges: &'a [Vec<Edge>],
    ) -> impl Iterator<Item = Schedule> + 'a {
        let mut choices = vec![None; steps.len()];
        let mut stack = Vec::new();
        let mut done = false;
        std::iter::from_fn(move || {
            if done {
                return None;
            }
            let mut live = vec![false; edges.len()];
            live[0] = true;
            let mut path = Vec::new();
            for &b in order {
                if !live[b] {
                    continue;
                }
                path.push(b);
                for &(to, test) in &edges[b] {
                    if let Some((cond, yes)) = test {
                        let id = origin(steps, cond);
                        if self.split[id] {
                            let selected = choices[id].get_or_insert_with(|| {
                                stack.push(id);
                                true
                            });
                            if *selected != yes {
                                continue;
                            }
                        }
                    }
                    live[to] = true;
                }
            }
            let schedule = Schedule {
                order: path,
                live,
                choices: choices.clone(),
            };
            loop {
                let Some(&id) = stack.last() else {
                    done = true;
                    break;
                };
                if choices[id] == Some(true) {
                    choices[id] = Some(false);
                    break;
                }
                choices[id] = None;
                stack.pop();
            }
            Some(schedule)
        })
    }
}

impl Domain<'_> {
    pub(super) fn diverging_threads(
        &self,
        cond: usize,
        launch_width: Option<usize>,
    ) -> Option<String> {
        let width = launch_width.filter(|&w| (2..=1024).contains(&w))?;
        let step = &self.steps[origin(self.steps, cond)];
        let at = format!("{}:{}:{}", step.source, step.pos.line, step.pos.column);
        if self.limits.len() == 1 && self.guard(cond).is_some() {
            return Some(format!(
                "between threads 0 and 1 for a one-element tail at {at}"
            ));
        }
        let domain = Domain {
            steps: self.steps,
            block: self.block,
            limits: self.limits.clone(),
            width,
        };
        let first = domain.branch(cond, 0)?;
        let other = (1..width).find(|&t| domain.branch(cond, t) == Some(!first))?;
        Some(format!("between threads 0 and {other} at {at}"))
    }
}
