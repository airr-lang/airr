//! Storage decisions shared by the checker and Rust emission. The checker
//! verifies borrowed buffers before compilation. The backend repeats the
//! proof with its actual rewrites, liveness and vector representation.
mod elements;
pub(crate) mod live;

use crate::{
    check::{Checked, Instruction, Terminator, graph},
    diagnostic::Diagnostic,
    modules::Project,
    rewrites::Rewrites,
    value::{Element, Operator, Ty},
};
use airr_proof_ir::vc::storage::{Effect, Origin, Region, Target};
pub(crate) use elements::Access;
use elements::{Elements, plain_record, scalar};
use live::VecMoves;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum VectorStorage {
    SharedView,
    FixedView,
    Owned,
    Snapshot,
}

pub(crate) fn scalar_vector(ty: &Ty) -> bool {
    matches!(ty, Ty::Vector(e @ Element::Struct(_)) if e.ty().float16().is_some())
        || matches!(
            ty,
            Ty::Vector(
                Element::I64
                    | Element::Usize
                    | Element::F64
                    | Element::RustNumber(_)
                    | Element::Bool
                    | Element::U8
                    | Element::Char
            )
        )
}

pub(crate) fn borrowable_element(ty: &Ty) -> bool {
    scalar(ty) || plain_record(ty) || *ty == Ty::String
}

enum Scope {
    #[cfg(feature = "compiler")]
    Loops,
    Declaration,
    Calls,
}

pub(crate) struct Lowering<'a> {
    program: &'a Checked,
    rewrites: &'a Rewrites,
    moves: &'a VecMoves,
    live: &'a [bool],
    pub elements: Elements,
    storage: VectorStorage,
}

// Use the same move decisions, borrowed fields and crossed stores as
// the host emitter. The emitter repeats the check after its own rewrites.
pub(crate) fn check_borrowed_storage(
    project: &Project<'_>,
    program: &Checked,
    declaration: Option<&str>,
) -> Result<(), Diagnostic> {
    let mut rewrites = Rewrites::analyze(program);
    let live = live::values(program, &rewrites);
    let moves = VecMoves::analyze(program, &mut rewrites, &live, false, &Default::default());
    let outer = live::outer_locals(program, &rewrites);
    Lowering::analyze(
        program,
        &rewrites,
        &moves,
        &live,
        &outer,
        VectorStorage::SharedView,
    )
    .check_borrows(project, declaration)
}

impl<'a> Lowering<'a> {
    pub(crate) fn analyze(
        program: &'a Checked,
        rewrites: &'a Rewrites,
        moves: &'a VecMoves,
        live: &'a [bool],
        outer: &[bool],
        storage: VectorStorage,
    ) -> Self {
        let elements = elements::analyze(program, rewrites, moves, live, outer, storage);
        Self {
            program,
            rewrites,
            moves,
            live,
            elements,
            storage,
        }
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn loops(&self, name: &str) -> Target {
        target(name, self, Scope::Loops)
    }

    pub(crate) fn check_borrows(
        &self,
        project: &Project<'_>,
        declaration: Option<&str>,
    ) -> Result<(), Diagnostic> {
        let program = self.program;
        let Some(first) = program.steps.iter().position(|s| s.allocation_bound) else {
            return Ok(());
        };
        let scope = if declaration.is_some() {
            Scope::Declaration
        } else {
            Scope::Calls
        };
        let name = declaration.unwrap_or("bound_arguments");
        let graph = target(name, self, scope);
        let fail = |id: usize, why: &str| {
            let step = program.steps.get(id).unwrap_or(&program.steps[first]);
            Diagnostic::new(
                "EffectError",
                step.pos,
                format!("#[no_alloc] cannot verify vector storage: {why}"),
            )
            .in_file(&step.source)
        };
        let mut session = project.contracts.borrow_mut();
        if session.uses_trusted_solver() {
            return Err(fail(first, "requires locally checked bounds"));
        }
        let site = &program.steps[first];
        let proof = match session.borrowed_proof(site.pos)? {
            Some(proof) => proof,
            None => graph.prove().map_err(|e| fail(first, &e.to_string()))?,
        };
        let result = &graph.verify(&proof).map_err(|e| {
            Diagnostic::new(
                "VerificationError",
                site.pos,
                format!("invalid borrowed storage evidence: {e}"),
            )
            .in_file(&site.source)
        })?[0];
        if let Some((why, id)) = &result.unknown {
            return Err(fail(*id, why));
        }
        if let Some(&id) = result.unresolved.first() {
            return Err(fail(id, "reachable error diagnostic"));
        }
        if project.cfg.vc_input.is_some() || project.cfg.vc_output.is_some() {
            session.record_borrowed_storage(graph, proof);
        }
        Ok(())
    }
}

fn target(name: &str, lowering: &Lowering<'_>, scope: Scope) -> Target {
    use Operator::*;
    let Lowering {
        program,
        rewrites,
        moves,
        live,
        ref elements,
        storage,
    } = *lowering;
    let steps = &program.steps;
    let mut buffers = BTreeMap::new();
    let mut shared = BTreeSet::new();
    let mut member = vec![None; program.blocks.len()];
    let mut regions = vec![];
    let loops = match scope {
        #[cfg(feature = "compiler")]
        Scope::Loops => true,
        Scope::Declaration | Scope::Calls => false,
    };
    let regions_to_check = if loops {
        graph::cycles(&program.blocks)
    } else {
        // Include setup, all returns and error arms of the borrowed call.
        // Other code in this frame still determines origins and last uses.
        vec![(0..program.blocks.len()).rev().collect()]
    };
    for blocks in regions_to_check {
        for &b in &blocks {
            member[b] = Some(regions.len());
        }
        let header = *blocks.last().unwrap();
        regions.push(Region {
            header,
            line: 0,
            blocks,
            edges: vec![],
            exit_reads: BTreeMap::new(),
            effects: vec![],
        });
    }
    let op = |id: usize| {
        rewrites
            .instructions
            .get(&id)
            .unwrap_or(&steps[id].instruction)
    };
    let simple = |id: usize| scalar(&steps[id].ty) || steps[id].ty == Ty::Null;
    let mut workers = false;
    for (id, step) in steps.iter().enumerate() {
        let instruction = op(id);
        // Iterator construction and worker launches can freeze a source
        // in place, without introducing another SSA version of that source.
        if let Instruction::Apply(Construct(_), args) = instruction {
            shared.extend(
                args.iter()
                    .copied()
                    .filter(|&v| matches!(steps[v].ty, Ty::Vector(_))),
            );
        }
        workers |= matches!(instruction, Instruction::Apply(Thread(_), _));
        if let Ty::Vector(e) = &step.ty {
            let ty = e.ty();
            let origin = if let Some(&v) = elements.swap_source(id) {
                Origin::Move(v)
            } else if moves.owner(id).is_some() || !borrowable_element(&ty) {
                Origin::Unknown
            } else {
                match instruction {
                    Instruction::Apply(Vector, _) => Origin::Local,
                    Instruction::BlockArgument(_) if step.block != 0 => Origin::Join(vec![]),
                    Instruction::BlockArgument(_) if matches!(scope, Scope::Declaration) => {
                        Origin::Local
                    }
                    Instruction::Alias(v) if moves.step(id, *v) => Origin::Move(*v),
                    _ => Origin::Unknown,
                }
            };
            buffers.insert(id, origin);
        }
        let Some(region) = member[step.block] else {
            continue;
        };
        if !live[id] || step.analysis_only || elements.omitted.contains(&id) {
            continue;
        }
        let r = &mut regions[region];
        if !loops && !step.allocation_bound {
            // A caller can keep a version live across the checked call.
            // Include reads and definitions, without charging the caller's
            // own allocations or requiring its other buffers to be local.
            let inputs = if let Some(v) = elements.swap_source(id) {
                std::slice::from_ref(v)
            } else {
                instruction.inputs()
            };
            for &v in inputs {
                if matches!(steps[v].ty, Ty::Vector(_)) {
                    r.effects.push((step.block, id, Effect::Observe(v)));
                }
            }
            if buffers.contains_key(&id) {
                r.effects.push((step.block, id, Effect::Define));
            }
            continue;
        }
        if r.line == 0
            || step.block == r.header && matches!(instruction, Instruction::BlockArgument(_))
        {
            r.line = step.pos.line;
        }
        let effect = if let Some(&Access::Swap {
            vector: v, reads, ..
        }) = elements.accesses.get(&id)
        {
            // elements::analyze matched two consecutive loads immediately
            // followed by the two crossed writes. Check both original loads.
            if reads.into_iter().all(|(i, _)| {
                !rewrites.instructions.contains_key(&i)
                    && (steps[i].proven_safe || steps[i].refined_index())
            }) {
                Effect::ProvenSwap(v)
            } else {
                Effect::Swap(v)
            }
        } else {
            match instruction {
                Instruction::BlockArgument(_) if simple(id) || buffers.contains_key(&id) => {
                    continue;
                }
                Instruction::Literal(_) | Instruction::Alias(_) if simple(id) => continue,
                Instruction::Alias(v) if matches!(buffers.get(&id), Some(Origin::Move(_))) => {
                    Effect::Move(*v)
                }
                Instruction::Apply(Index, args)
                    if matches!(args.as_slice(), [v,i]
                    if matches!(steps[*v].ty,Ty::Vector(_)) && steps[*i].ty == Ty::I64
                    && (scalar(&step.ty) || elements.borrowed(id))) =>
                {
                    if !rewrites.instructions.contains_key(&id)
                        && (step.refined_index() || (step.proven_safe && elements.borrowed(id)))
                    {
                        Effect::ProvenRead(args[0])
                    } else {
                        Effect::Read {
                            buffer: args[0],
                            checked: elements.borrowed(id)
                                || rewrites.instructions.contains_key(&id)
                                || !step.proven_safe,
                        }
                    }
                }
                Instruction::Apply(Field(_), args)
                    if matches!(elements.accesses.get(&id), Some(Access::Field { .. })) =>
                {
                    // Keep the vector live until the last use of the borrowed element.
                    let Instruction::Apply(Index, read) = op(args[0]) else {
                        unreachable!()
                    };
                    Effect::Read {
                        buffer: read[0],
                        checked: false,
                    }
                }
                Instruction::Apply(Length, args) if args.len() == 1 => Effect::Length(args[0]),
                Instruction::Apply(AddOverflows | SubOverflows | MulOverflows, _) => {
                    Effect::MayDiagnose
                }
                Instruction::Apply(Add | Sub | Mul, args)
                    if simple(id)
                        && args.iter().all(|&v| simple(v))
                        && (!step.proven_safe || step.overflow_guard.is_some()) =>
                {
                    Effect::MayDiagnose
                }
                Instruction::Apply(
                    Add | Sub | Mul | WrappingAdd | WrappingSub | WrappingMul | Eq | Ne | Le | Lt
                    | Ge | Gt | Not,
                    args,
                ) if simple(id) && args.iter().all(|&v| simple(v)) => continue,
                Instruction::RustCall(..) => Effect::External,
                Instruction::Alias(_) | Instruction::Apply(Index, _) => Effect::Copy,
                _ => Effect::Other,
            }
        };
        r.effects.push((step.block, id, effect));
    }
    if workers {
        shared.extend(buffers.keys().copied());
    }
    if program.is_async || storage == VectorStorage::FixedView {
        for r in &mut regions {
            r.effects.insert(0, (r.header, r.header, Effect::Other));
        }
    }

    // Mirror flow::Values::assign. An unused parameter has no assignment.
    // Forward every actual move into the join, including loop backedges.
    for (b, block) in program.blocks.iter().enumerate() {
        if let Some(region) = member[b] {
            for to in graph::successors(block) {
                regions[region].edges.push((b, to));
            }
            if !loops && matches!(block.end, Some(Terminator::Return)) {
                for &v in &program.outputs {
                    if buffers.contains_key(&v) {
                        regions[region].effects.push((b, v, Effect::Observe(v)));
                    }
                }
            }
        }
        let Some(Terminator::Jump { to, args }) = &block.end else {
            continue;
        };
        for (&v, &dest) in args.iter().zip(&program.blocks[*to].arguments) {
            if dest == v || moves.unused_param(dest) || simple(v) {
                continue;
            }
            let moved = moves.owner(dest).is_none()
                && moves.edge(b, v)
                && buffers.contains_key(&v)
                && buffers.contains_key(&dest);
            if let Some(origin) = buffers.get_mut(&dest) {
                if !moved {
                    *origin = Origin::Unknown;
                } else if let Origin::Join(inputs) = origin {
                    inputs.push(v);
                }
            }
            let transfer = || {
                if moved {
                    Effect::Transfer {
                        from: v,
                        successor: *to,
                    }
                } else {
                    Effect::Copy
                }
            };
            if !loops && !steps[dest].allocation_bound {
                if buffers.contains_key(&v) {
                    regions[0].effects.push((b, dest, Effect::Observe(v)));
                }
                continue;
            }
            if let Some(r) = member[b] {
                regions[r].effects.push((b, dest, transfer()));
            }
            if member[*to] != member[b]
                && let Some(r) = member[*to]
            {
                regions[r].effects.push((b, dest, transfer()));
            }
        }
    }
    if loops && !regions.is_empty() {
        let boundary = exit_inputs(program, moves, &buffers, |id| {
            if !live[id] || steps[id].analysis_only {
                return &[];
            }
            if let Some(v) = elements.swap_source(id) {
                return std::slice::from_ref(v);
            }
            op(id).inputs()
        });
        for (i, region) in regions.iter_mut().enumerate() {
            for &(_, to) in &region.edges {
                if member[to] != Some(i) {
                    region
                        .exit_reads
                        .entry(to)
                        .or_insert_with(|| boundary[to].iter().copied().collect());
                }
            }
        }
    }
    Target {
        function: name.to_owned(),
        buffers,
        shared,
        regions,
    }
}

// Collect the uses a loop must preserve after control leaves it. Derive
// these from the rewritten program, independently of last-use decisions.
// A block parameter is live at entry, with its input read on the jump.
fn exit_inputs<'a>(
    program: &Checked,
    moves: &VecMoves,
    buffers: &BTreeMap<usize, Origin>,
    inputs: impl Fn(usize) -> &'a [usize],
) -> Vec<BTreeSet<usize>> {
    let mut predecessors = vec![vec![]; program.blocks.len()];
    let mut boundary = vec![BTreeSet::new(); program.blocks.len()];
    let mut pending = vec![];
    let mut read = |b, v| {
        if buffers.contains_key(&v) {
            pending.push((b, v));
        }
    };
    for (id, step) in program.steps.iter().enumerate() {
        for &v in inputs(id) {
            read(step.block, v);
        }
    }
    for (b, block) in program.blocks.iter().enumerate() {
        for to in graph::successors(block) {
            predecessors[to].push(b);
        }
        if let Some(chunks) = block.chunks_loop {
            read(b, chunks.source);
        }
        match &block.end {
            Some(Terminator::Jump { to, args }) => {
                for (&v, &dest) in args.iter().zip(&program.blocks[*to].arguments) {
                    if !moves.unused_param(dest) {
                        read(b, v);
                    }
                }
            }
            Some(Terminator::Return) => {
                for &v in &program.outputs {
                    read(b, v);
                }
            }
            _ => {}
        }
    }
    while let Some((b, v)) = pending.pop() {
        let def = &program.steps[v];
        if def.block == b {
            if matches!(def.instruction, Instruction::BlockArgument(_)) {
                boundary[b].insert(v);
            }
        } else if boundary[b].insert(v) {
            pending.extend(predecessors[b].iter().map(|&p| (p, v)));
        }
    }
    boundary
}
