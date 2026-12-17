//! Symbolic member of a packed product. Binding checks the nonlinear
//! products. Prefixes are either checked by the host or scanned on device.
//! Here the group number, coordinates and all lengths remain arbitrary.
use super::*;
use airr_host_std::tensor::TileProduct;

fn count_bounds(
    vc: &mut Conditions,
    operations: &mut Vec<usize>,
    body: &Checked,
    op: usize,
    groups: &V,
    z: &V,
) -> serde_json::Value {
    let [
        chunk,
        lane,
        prior,
        local,
        count,
        capacity,
        next,
        other,
        other_lane,
        row,
        last,
    ] = std::array::from_fn(|_| vc.fresh(Sort::Int));
    let mut prove = |kind: &str, facts: &[V], goal: V| {
        let at = body.steps[op].pos;
        vc.push(at.line, at.column, kind, facts, &goal);
        operations.push(op);
    };
    let w = TileProduct::COUNT_WIDTH;
    let limit = TileProduct::MAX_COUNT;
    let width = NonZeroU32::new(w as u32).unwrap();
    let (chunks, _) = groups.plus(w - 1).div_rem_positive(width);
    let item = chunk.times(w).plus(&lane);
    let live = [
        groups.between(1, 65535),
        chunk.index(&chunks),
        lane.index(&w.into()),
        item.lt(groups),
    ];
    prove(
        "count_prefix_access",
        &live,
        item.index(groups)
            .and(item.plus(1).times(4).le(groups.times(4)))
            .and(item.plus(1).between(1, groups))
            .and(item.plus(2).times(8).le(groups.plus(1).times(8))),
    );
    let (q, r) = z.div_rem_positive(width);
    let selected = [groups.between(1, 65535), z.index(groups)];
    prove(
        "count_prefix_coverage",
        &selected,
        q.index(&chunks)
            .and(r.index(&w.into()))
            .and(q.times(w).plus(&r).eqv(z)),
    );
    prove(
        "count_pair_access",
        &selected,
        z.index(&groups.plus(1))
            .and(z.plus(1).index(&groups.plus(1))),
    );
    let mut ordered = live.to_vec();
    ordered.extend([
        other.index(&chunks),
        other_lane.index(&w.into()),
        chunk
            .lt(&other)
            .or(chunk.eqv(&other).and(lane.lt(&other_lane))),
    ]);
    prove(
        "count_prefix_unique",
        &ordered,
        item.plus(1).lt(other.times(w).plus(&other_lane).plus(1)),
    );
    let mut padding = live[..3].to_vec();
    padding.push(groups.le(&item));
    // Masked lanes form pointers at element zero. The scan still reads
    // the last lane of a partial chunk to carry its inclusive sum.
    let safe = item.lt(groups).choose(&item, &0.into());
    prove(
        "count_prefix_padding",
        &padding,
        safe.eqv(0)
            .and(safe.index(groups))
            .and(safe.plus(1).index(&groups.plus(1)))
            .and(item.lt(chunks.times(w))),
    );
    // A block scans nonnegative integer counts. Clamp after adding the
    // preceding chunk's final boundary. Padded lanes contribute zero.
    let prefix = [
        capacity.between(0, i64::MAX / 4),
        prior.between(0, &capacity),
        lane.index(&w.into()),
        local.between(0, lane.times(limit)),
        count.between(0, limit),
    ];
    let end = prior.plus(&local);
    let added = end.plus(&count);
    let clamp = |x: &V| x.lt(&capacity).choose(x, &capacity);
    prove(
        "count_exact_sum",
        &prefix,
        added
            .between(0, i64::MAX)
            .and(local.plus(&count).le(w * limit)),
    );
    prove(
        "count_monotone",
        &prefix,
        clamp(&added).between(clamp(&end), &capacity),
    );
    prove(
        "count_clipped_rows",
        &prefix,
        clamp(&added).minus(clamp(&end)).between(0, &count),
    );
    prove(
        "count_chunk_carry",
        &prefix,
        clamp(&added).eqv(clamp(&clamp(&end).plus(&count))),
    );
    let mut pad = prefix.to_vec();
    pad.push(count.eqv(0));
    prove("count_padding_carry", &pad, clamp(&added).eqv(clamp(&end)));
    // Extending a filled prefix [0, prior) by [prior, next) covers
    // [0, next) exactly once. No such write touches the pre-zeroed tail.
    let segment = [
        capacity.between(0, i64::MAX / 4),
        prior.between(0, &next),
        next.between(0, &last),
        last.between(0, &capacity),
        row.index(&capacity),
    ];
    let inside = row.minus(&prior).index(&next.minus(&prior));
    prove(
        "count_segment_coverage",
        &segment,
        row.index(&next)
            .eqv(row.index(&prior).or(inside.clone()))
            .and(row.index(&prior).and(inside.clone()).not()),
    );
    let tail = row.minus(&last).index(&capacity.minus(&last));
    prove(
        "count_zero_suffix",
        &segment,
        row.index(&last)
            .not()
            .eqv(tail.clone())
            .and(inside.and(tail).not()),
    );
    json!({"chunk":chunk,"lane":lane,"prior":prior,"local":local,"count":count,"capacity":capacity,"next":next,"other":other,"other_lane":other_lane,"row":row,"last":last})
}

pub(in super::super) fn verify_runtime(
    project: &Project<'_>,
    body: &Checked,
    owner: usize,
    name: &str,
    pos: Position,
    launch_op: &TensorOp,
) -> Result<(), Diagnostic> {
    let (sig, ordinal, counted) = match launch_op {
        TensorOp::LaunchCountedProduct(sig, ordinal) => (sig, *ordinal, true),
        TensorOp::LaunchGroupedProduct(sig, ordinal) => (sig, *ordinal, false),
        _ => unreachable!("expected a grouped product"),
    };
    let fail = |e: airr_host_std::tensor::Error| Diagnostic::new("TileError", pos, e.to_string());
    let post = sig.post.steps();
    let plan = sig.plan(&post);
    let input = format(
        body.steps[body.blocks[0].arguments[0]]
            .ty
            .tensor_parts()
            .unwrap()
            .1,
    )
    .unwrap();
    let output = format(&sig.output).unwrap();
    let ir = if counted {
        plan.counted_mlir(dtype(input), dtype(output))
    } else {
        plan.runtime_group_mlir(dtype(input), dtype(output))
    }
    .map_err(fail)?;
    let types = plan
        .post
        .dense_types(1, [sig.height, sig.width])
        .map_err(fail)?;
    let find = |predicate: fn(&TensorOp) -> bool| {
        body.steps.iter().position(|s|matches!(&s.instruction,Instruction::Apply(Operator::Tensor(t),_) if predicate(t))).unwrap()
    };
    let op = find(|op| matches!(op, TensorOp::TileProduct(..)));
    let write = find(|op| matches!(op, TensorOp::TileStore));

    let mut vc = Conditions::default();
    let mut triple = || std::array::from_fn::<_, 3, _>(|_| vc.fresh(Sort::Int));
    let shape = triple();
    let grid = triple();
    let blocks = triple();
    let lanes = triple();
    let elements = triple();
    let other = triple();
    let [groups, z, field] = triple();
    let [start, end, total] = triple();
    let [base, next_base, next_col] = triple();
    let launch = [vc.fresh(Sort::Int), vc.fresh(Sort::Int)];
    let mut operations = vec![];
    let scan = counted.then(|| count_bounds(&mut vc, &mut operations, body, op, &groups, &z));
    let mut prove = |id: usize, kind: &str, facts: &[V], goal: V| {
        let at = body.steps[id].pos;
        vc.push(at.line, at.column, kind, facts, &goal);
        operations.push(id);
    };
    if !counted {
        let slot = z.times(7).plus(&field);
        prove(
            op,
            "group_record_range",
            &[
                groups.between(1, 65535),
                z.index(&groups),
                field.index(&7.into()),
            ],
            slot.index(&groups.times(7))
                .and(slot.plus(1).times(8).le(i64::MAX)),
        );
    }
    let mut domains = vec![];
    let coords: [V; 3] = std::array::from_fn(|axis| {
        let id = if axis == 2 { op } else { write };
        let w = plan.block[axis];
        let (n, g, b, l, e, t) = (
            &shape[axis],
            &grid[axis],
            &blocks[axis],
            &lanes[axis],
            &elements[axis],
            &other[axis],
        );
        let max = [i32::MAX, 65535, 256][axis];
        // g = ceil(n / w), including the empty axis.
        let bounds = [
            g.between(0, max),
            n.between(0, g.times(w)),
            g.minus(1).times(w).lt(n),
        ];
        if counted && axis == 0 {
            // Every live row tile is either an initial block or has one
            // strictly smaller predecessor. No initial block has one.
            let stride = &launch[0];
            let mut active = bounds.to_vec();
            active.extend([stride.between(1, i32::MAX), b.index(g)]);
            let prev = b.minus(stride);
            prove(
                id,
                "count_stride_coverage",
                &active,
                b.index(stride).or(prev.index(g).and(prev.lt(b))),
            );
            prove(
                id,
                "count_stride_progress",
                &active,
                b.lt(b.plus(stride)).and(b.plus(stride).le(i64::MAX)),
            );
            active.push(t.index(g));
            prove(
                id,
                "count_stride_unique",
                &active,
                b.plus(stride)
                    .eqv(t.plus(stride))
                    .eqv(b.eqv(t))
                    .and(b.plus(stride).index(stride).not()),
            );
        } else if axis < 2 {
            let mut selected = bounds.to_vec();
            selected.extend([launch[axis].between(0, max), b.index(&launch[axis])]);
            prove(
                id,
                "group_rectangle",
                &selected,
                b.times(w).lt(n).eqv(b.index(g)),
            );
            // Only nonempty output rectangles participate in the host maxima.
            let mut covers = bounds.to_vec();
            covers.extend([
                shape[1 - axis].between(1, i64::MAX),
                launch[axis].between(g, max),
                b.index(g),
            ]);
            prove(id, "group_grid_coverage", &covers, b.index(&launch[axis]));
        } else {
            let mut live = bounds.to_vec();
            live.push(b.index(g));
            let before = b.times(w);
            let after = before.plus(w);
            prove(op, "k_loop_initial", &[b.eqv(0)], before.eqv(0));
            prove(op, "k_zero_skips_loop", &bounds, n.eqv(0).eqv(g.eqv(0)));
            prove(
                op,
                "k_loop_decreases",
                &live,
                g.minus(b.plus(1)).between(0, g.minus(b).minus(1)),
            );
            prove(
                op,
                "k_loop_step",
                &live,
                before.lt(n).and(after.eqv(b.plus(1).times(w))),
            );
            let mut full = live.clone();
            full.extend([b.plus(1).lt(g), l.index(&w.into())]);
            prove(op, "k_full_lanes", &full, before.plus(l).lt(n));
            live.push(b.plus(1).eqv(g));
            prove(op, "k_loop_exit", &live, n.minus(&before).between(1, w));
            live.push(l.index(&w.into()));
            prove(
                op,
                "k_tail_lanes",
                &live,
                before.plus(l).lt(n).eqv(l.lt(n.minus(&before))),
            );
        }
        let i = b.times(w).plus(l);
        let mut active = bounds.to_vec();
        active.extend([b.index(g), l.index(&w.into())]);
        prove(id, "axis_fits", &active, i.between(0, i64::MAX));
        let (q, r) = e.div_rem_positive(NonZeroU32::new(w as u32).unwrap());
        let mut coverage = bounds.to_vec();
        coverage.push(e.index(n));
        prove(
            id,
            "axis_coverage",
            &coverage,
            q.index(g)
                .and(r.index(&w.into()))
                .and(q.times(w).plus(r).eqv(e)),
        );
        let mut pair = active.clone();
        pair.extend([t.index(g), i.between(t.times(w), t.times(w).plus(w - 1))]);
        prove(
            id,
            "axis_unique",
            &pair,
            b.eqv(t).and(i.minus(t.times(w)).eqv(l)),
        );
        active.push(i.lt(n));
        domains.push(active);
        i
    });

    let bytes = |x: Format| if x == Format::F32 { 4usize } else { 2 };
    for (id, kind, a, b, size) in [
        (op, "read_a", 0, 2, bytes(input)),
        (op, "read_b", 2, 1, bytes(input)),
        (op, "read_bias", 0, 1, 4),
        (write, "write_result", 0, 1, bytes(output)),
    ] {
        let mut live: Vec<_> = domains[a].iter().chain(&domains[b]).cloned().collect();
        let col = &coords[b];
        let cols = &shape[b];
        prove(
            id,
            kind,
            &live,
            coords[a].index(&shape[a]).and(col.index(cols)),
        );
        // Each live row is in [start,end), where end is the next
        // packed prefix or the checked length of the final vector.
        live.extend([
            total.between(1, i64::MAX / 4),
            start.between(0, &base),
            base.plus(cols).le(&end),
            end.le(&total),
        ]);
        let offset = base.plus(col).times(size);
        prove(
            id,
            "group_byte_range",
            &live,
            offset
                .between(start.times(size), i64::MAX)
                .and(offset.plus(size).le(end.times(size)))
                .and(end.times(size).le(total.times(size))),
        );
        if id == write {
            let mut rows = live.clone();
            rows.extend([
                next_col.index(cols),
                base.plus(cols)
                    .le(&next_base)
                    .or(base.eqv(&next_base).and(col.lt(&next_col))),
            ]);
            prove(
                id,
                "disjoint_writes",
                &rows,
                offset.plus(size).le(next_base.plus(&next_col).times(size)),
            );
            live.push(end.le(&next_base));
            prove(
                id,
                "disjoint_groups",
                &live,
                offset.plus(size).le(next_base.times(size)),
            );
        }
    }

    // Numeric induction uses an arbitrary incoming f32 carry. A live
    // strict lane performs a separate multiply/add. For opaque mmaf
    // only the epilogue is checked numerically, not the hardware result.
    let mut step = sig.clone();
    step.k = usize::from(!sig.mma);
    let prefixes = if sig.mma { &[][..] } else { &[1][..] };
    let numeric = formula(&step, prefixes, input, output, write, &types, None);
    let arithmetic = if sig.mma {
        "opaque_mmaf"
    } else {
        "ordered_mul_add"
    };
    if project.cfg.vc_report {
        let mode = if counted {
            "device counts"
        } else {
            "runtime groups"
        };
        eprintln!(
            "Tile {name} {mode} chunk={} arithmetic={arithmetic}",
            sig.chunk
        );
    }
    let mut target = json!({"model":"tile-grouped-runtime-v1","module":owner,"function":name,"position":pos,
        "device":{"ordinal":ordinal,"signature":sig,"input":input,"arithmetic":arithmetic,
        "fields":["M","N","K","A","B","C","ceil(K/chunk)"],"max_groups":65535,"max_steps":256,
        "mlir_digest":digest(ir.as_bytes())},
        "variables":{"shape":shape,"grid":grid,"launch":launch,"block":blocks,"lane":lanes,"element":elements,"other":other,
        "groups":groups,"plane":z,"field":field,"start":start,"end":end,"total":total,"base":base,"next_base":next_base,"next_col":next_col},
        "goal_operations":operations,"conditions":vc});
    if let Some(scan) = scan {
        target["model"] = json!("tile-grouped-counts-v1");
        target["variables"]["scan"] = scan;
        target["device"]["fields"] = json!(["row_start", "row_end"]);
        target["device"]["prefix"] = json!({
            "mlir_digest":digest(TileProduct::count_prefix_mlir().as_bytes()),
            "width":TileProduct::COUNT_WIDTH,"max_count":TileProduct::MAX_COUNT,
            "input":"f32","invalid":0,"sum":"i64","clamp":"A.rows","suffix":"zero",
            "stride":"grid.x","shapes":["R,K","G,K,N","R,N","G"]
        });
    }
    project
        .contracts
        .borrow_mut()
        .check_device(project, name, pos, &vc, target, Some(&numeric))
}
