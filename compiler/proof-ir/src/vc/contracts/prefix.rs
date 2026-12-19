//! Prefixes keep the original coordinates. Instantiate the read, write,
//! occurrence and frame lemmas with the very same swap and count as Count.
use super::*;

pub(super) fn declare(b: &mut Builder) -> Result<()> {
    let [xs, ys, m, k, i, j, x, y, a, h, hi, hj, e, le] = [
        "xs", "ys", "m", "k", "i", "j", "x", "y", "a", "h", "hi", "hj", "e", "le",
    ]
    .map(Var);
    let common = [(A, TYPE), (xs, b.arr()), (ys, b.arr()), (m, N)];
    let agree = b.call("Sequence.agrees", &[A, xs, ys, m]);
    b.def(
        "Sequence.agrees",
        &common,
        PROP,
        b.pi(
            &[(i, N), (hi, b.lt(i, m))],
            b.eq(A, b.at(xs, i), b.at(ys, i)),
        ),
    )?;
    let mut args = common.to_vec();
    args.extend([(k, N), (a, agree), (h, b.le(k, m))]);
    b.thm(
        "Sequence.reborrow",
        &args,
        b.call("Sequence.agrees", &[A, xs, ys, k]),
        b.call("shorter", &[A, xs, ys, m, k, a, h]),
    )?;

    let mut args = common.to_vec();
    args.extend([(i, N), (x, A), (y, A), (a, agree), (e, b.eq(A, x, y))]);
    b.thm(
        "Sequence.putSame",
        &args,
        b.call("Sequence.agrees", &[A, b.put(xs, i, x), b.put(ys, i, y), m]),
        b.call(
            "same_store",
            &[
                A,
                xs,
                ys,
                m,
                x,
                y,
                b.call("Sequence.selectAfter", &[A, i]),
                a,
                e,
            ],
        ),
    )?;

    let mut args = common.to_vec();
    args.extend([
        (i, N),
        (j, N),
        (a, agree),
        (hi, b.lt(i, m)),
        (hj, b.lt(j, m)),
    ]);
    let first = b.call(
        "Sequence.putSame",
        &[
            A,
            xs,
            ys,
            m,
            i,
            b.at(xs, j),
            b.at(ys, j),
            a,
            b.app(a, &[j, hj]),
        ],
    );
    b.thm(
        "Sequence.swapSame",
        &args,
        b.call(
            "Sequence.agrees",
            &[A, b.swap(xs, i, j), b.swap(ys, i, j), m],
        ),
        b.call(
            "Sequence.putSame",
            &[
                A,
                b.put(xs, i, b.at(xs, j)),
                b.put(ys, i, b.at(ys, j)),
                m,
                j,
                b.at(xs, i),
                b.at(ys, i),
                first,
                b.app(a, &[i, hi]),
            ],
        ),
    )?;

    let boolean = Global("Bool");
    args.push((le, b.arrow(A, b.arrow(A, boolean))));
    let cmp = |t| b.app(le, &[b.at(t, i), b.at(t, j)]);
    b.thm(
        "Sequence.compare",
        &args,
        b.eq(boolean, cmp(xs), cmp(ys)),
        b.call(
            "compare_reads",
            &[A, boolean, xs, ys, m, i, j, le, a, hi, hj],
        ),
    )?;

    let mid = b.put(xs, i, b.at(xs, j));
    let last = b.swap(xs, i, j);
    let ne = |idx, lt| {
        b.call(
            "distinct_reverse",
            &[k, idx, b.call("Nat.lt_of_lt_of_le", &[idx, m, k, lt, h])],
        )
    };
    let left = b.miss(xs, i, b.at(xs, j), k, ne(i, hi));
    let right = b.miss(mid, j, b.at(xs, i), k, ne(j, hj));
    b.thm(
        "Sequence.outside",
        &[
            (A, TYPE),
            (xs, b.arr()),
            (i, N),
            (j, N),
            (m, N),
            (k, N),
            (hi, b.lt(i, m)),
            (hj, b.lt(j, m)),
            (h, b.le(m, k)),
        ],
        b.eq(A, b.at(last, k), b.at(xs, k)),
        b.poly(
            "Eq.trans",
            &[1],
            &[A, b.at(last, k), b.at(mid, k), b.at(xs, k), right, left],
        ),
    )?;
    occurrence(b)?;
    frame(b)
}

fn occurrence(b: &mut Builder) -> Result<()> {
    let [xs, i, n, hi, x, h, k, e] = ["xs", "i", "n", "hi", "x", "h", "k", "e"].map(Var);
    let z = b.at(xs, i);
    let count = b.count(xs, z, n);
    let one = b.hit_at_self(
        N,
        b.eq(A, z, z),
        b.app(DEC, &[z, z]),
        b.refl(A, z),
        Num(1),
        Num(0),
    );
    let pos = b.call(
        "positive_count",
        &[
            b.counts(xs, z),
            b.increments(xs, z),
            i,
            b.step(xs, z),
            one,
            n,
            hi,
        ],
    );
    b.thm(
        "Sequence.present",
        &[
            (A, TYPE),
            b.dec(),
            (xs, b.arr()),
            (i, N),
            (n, N),
            (hi, b.lt(i, n)),
        ],
        b.poly("Ne", &[1], &[N, count, Num(0)]),
        b.call("distinct_reverse", &[count, Num(0), pos]),
    )?;

    let equal = b.eq(A, b.at(xs, k), x);
    let dec = b.app(DEC, &[b.at(xs, k), x]);
    let value = Var("value");
    let zero = |t| b.eq(N, t, Num(0));
    let check = b.lam(
        &[(k, N)],
        b.call(
            "Sequence.choice",
            &[
                N,
                equal,
                dec,
                Num(1),
                Num(0),
                b.lam(&[(value, N)], b.call("Or", &[equal, zero(value)])),
                b.lam(&[(e, equal)], b.call("Or.inl", &[equal, zero(Num(1)), e])),
                b.lam(
                    &[(Var("_"), b.call("Not", &[equal]))],
                    b.call("Or.inr", &[equal, zero(Num(0)), b.refl(N, Num(0))]),
                ),
            ],
        ),
    );
    let count = b.count(xs, x, n);
    let found = b.lam(&[(k, N)], b.call("And", &[b.lt(k, n), equal]));
    b.thm(
        "Sequence.locate",
        &[
            (A, TYPE),
            b.dec(),
            (xs, b.arr()),
            (x, A),
            (n, N),
            (h, b.poly("Ne", &[1], &[N, count, Num(0)])),
        ],
        b.poly("Exists", &[1], &[N, found]),
        b.call(
            "find_index",
            &[
                A,
                xs,
                x,
                b.counts(xs, x),
                b.increments(xs, x),
                b.refl(N, Num(0)),
                b.step(xs, x),
                check,
                n,
                b.call("Nat.pos_of_ne_zero", &[count, h]),
            ],
        ),
    )
}

fn frame(b: &mut Builder) -> Result<()> {
    let [xs, ys, m, n, k, z, h, r, i, j, perm, rest, bound, before] = [
        "xs", "ys", "m", "n", "k", "z", "h", "R", "i", "j", "perm", "rest", "bound", "before",
    ]
    .map(Var);
    let fixed = b.pi(
        &[(k, N), (h, b.le(m, k))],
        b.eq(A, b.at(ys, k), b.at(xs, k)),
    );
    let common = [
        (xs, b.arr()),
        (ys, b.arr()),
        (m, N),
        (n, N),
        (bound, b.le(m, n)),
        (perm, b.perm(xs, ys, m)),
        (rest, fixed),
    ];
    let mut args = vec![(A, TYPE), b.dec()];
    args.extend(common);
    let step = b.lam(
        &[(k, N), (h, b.le(m, k))],
        b.same_hit(b.at(ys, k), b.at(xs, k), z, b.app(rest, &[k, h])),
    );
    b.thm(
        "Sequence.extendCounts",
        &args,
        b.perm(xs, ys, n),
        b.lam(
            &[(z, A)],
            b.call(
                "extend_counts",
                &[
                    b.counts(xs, z),
                    b.counts(ys, z),
                    b.increments(xs, z),
                    b.increments(ys, z),
                    m,
                    b.refl(N, Num(0)),
                    b.step(xs, z),
                    b.step(ys, z),
                    b.at(perm, z),
                    step,
                    n,
                    bound,
                ],
            ),
        ),
    )?;

    let relation = (r, b.arrow(A, b.arrow(A, PROP)));
    b.def(
        "Sequence.settled",
        &[(A, TYPE), relation, (xs, b.arr()), (m, N), (n, N)],
        PROP,
        b.pi(
            &[
                (j, N),
                (Var("_"), b.le(m, j)),
                (Var("_"), b.lt(j, n)),
                (i, N),
                (Var("_"), b.lt(i, j)),
            ],
            b.app(r, &[b.at(xs, i), b.at(xs, j)]),
        ),
    )?;

    // At every settled index j, the arrays agree on the multiplicity
    // of ys[i] in the first j entries. Recover an old index strictly below j.
    let hj = Var("hj");
    let x = b.at(ys, i);
    let [s, t] = [xs, ys].map(|a| b.count(a, x, j));
    let e = Var("e");
    let same = b.call(
        "Sequence.extendCounts",
        &[A, DEC, xs, ys, m, j, hj, perm, rest, x],
    );
    let present = b.call("Sequence.present", &[A, DEC, ys, i, j, h]);
    let contradiction = b.poly(
        "Eq.trans",
        &[1],
        &[N, t, s, Num(0), b.symm(N, s, t, same), e],
    );
    let nonzero = b.lam(&[(e, b.eq(N, s, Num(0)))], b.at(present, contradiction));
    let inside = b.lam(
        &[(j, N), (hj, b.le(m, j)), (i, N), (h, b.lt(i, j))],
        b.call("Sequence.locate", &[A, DEC, xs, x, j, nonzero]),
    );
    let permuted = b.perm(xs, ys, n);
    let settled = b.call("Sequence.settled", &[A, r, ys, m, n]);
    let mut args = vec![(A, TYPE), b.dec(), relation];
    args.extend(common);
    args.push((before, b.call("Sequence.settled", &[A, r, xs, m, n])));
    b.thm(
        "Sequence.frame",
        &args,
        b.call("And", &[permuted, settled]),
        b.call(
            "And.intro",
            &[
                permuted,
                settled,
                b.call(
                    "Sequence.extendCounts",
                    &[A, DEC, xs, ys, m, n, bound, perm, rest],
                ),
                b.call("keep_settled", &[A, r, xs, ys, m, n, inside, rest, before]),
            ],
        ),
    )
}
