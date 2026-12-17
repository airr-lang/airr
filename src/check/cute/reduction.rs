//! Check the actual CuTe launch plan before it goes to the DSL bridge.
//! A and B share both the group number and the live width. A logical
//! position r denotes A[row,r] and B[r,col], even for strided views.
use super::{Match, Plan, Position};
use airr_proof_ir::vc::{Conditions, Sort, V};
use std::num::NonZeroU32;

pub(super) fn conditions(plan: &Plan, spans: &[usize], pos: Position) -> Match<Conditions> {
    let Plan::Mma {
        shape: [m, n, k],
        a_stride,
        b_stride,
        c_stride,
        groups,
    } = plan
    else {
        return Err("CuTe copy does not support VC options");
    };
    let [a, b, c] = spans else {
        return Err("expected three CuTe MMA spans");
    };
    let mut vc = Conditions::default();
    let [row, col, r, lane] = std::array::from_fn(|_| vc.fresh(Sort::Int));
    let mut push = |kind, facts: &[V], goal: V| vc.push(pos.line, pos.column, kind, facts, &goal);
    // The layout checker has already required exact grid dimensions,
    // non-overlapping writable C and representable element spans.
    for (index, size, width) in [(&row, *m, 16u32), (&col, *n, 8)] {
        let (q, rem) = index.div_rem_positive(NonZeroU32::new(width).unwrap());
        let w = i64::from(width);
        push(
            "cute_output_tile",
            &[index.index(&size.into())],
            q.index(&(size / w).into())
                .and(rem.index(&w.into()))
                .and(q.times(w).plus(rem).eqv(index)),
        );
    }
    for (kind, x, y, h, w, stride, span) in [
        ("cute_read_a", &row, &r, *m, *k, a_stride, *a),
        ("cute_read_b", &r, &col, *k, *n, b_stride, *b),
        ("cute_update_c", &row, &col, *m, *n, c_stride, *c),
    ] {
        let offset = x.times(stride[0]).plus(y.times(stride[1]));
        push(
            kind,
            &[x.index(&h.into()), y.index(&w.into())],
            offset.index(&span.into()),
        );
    }

    // Derive the prefix from the previous *live count*, independently
    // of the block number used by local_tile. A mask alone admits repeats.
    let mut next = 0usize;
    for &[group, live] in groups {
        let base = V::from(group).times(16);
        push(
            "cute_group_start",
            &[],
            base.eqv(next).and(V::from(live).between(1, 16)),
        );
        push(
            "cute_paired_mask",
            &[lane.index(&16.into())],
            lane.lt(live).eqv(base.plus(&lane).lt(*k)),
        );
        next += live;
    }
    push("cute_complete_k", &[], V::from(next).eqv(*k));
    Ok(vc)
}
