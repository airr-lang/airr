//! Interpret the abstract increments of Count.airr as indicators of one
//! arbitrary key. The count is only over the first n indices.
use super::*;

impl Builder {
    pub(super) fn arr(&self) -> Term {
        self.arrow(N, A)
    }
    pub(super) fn dec(&self) -> Param {
        (DEC, self.poly("DecidableEq", &[1], &[A]))
    }
    pub(super) fn at(&self, xs: Term, i: Term) -> Term {
        self.app(xs, &[i])
    }
    pub(super) fn put(&self, xs: Term, i: Term, x: Term) -> Term {
        self.call("Sequence.put", &[A, xs, i, x])
    }
    pub(super) fn swap(&self, xs: Term, i: Term, j: Term) -> Term {
        self.call("Sequence.swap", &[A, xs, i, j])
    }
    pub(super) fn hit(&self, x: Term, z: Term) -> Term {
        self.call("Sequence.hit", &[A, DEC, x, z])
    }
    pub(super) fn counts(&self, xs: Term, z: Term) -> Term {
        self.call("Sequence.count", &[A, DEC, xs, z])
    }
    pub(super) fn count(&self, xs: Term, z: Term, n: Term) -> Term {
        self.at(self.counts(xs, z), n)
    }
    pub(super) fn perm(&self, xs: Term, ys: Term, n: Term) -> Term {
        self.call("Sequence.permutation", &[A, DEC, xs, ys, n])
    }
    pub(super) fn increments(&self, xs: Term, z: Term) -> Term {
        let k = Var("k");
        self.lam(&[(k, N)], self.hit(self.at(xs, k), z))
    }
    pub(super) fn step(&self, xs: Term, z: Term) -> Term {
        let k = Var("k");
        self.lam(&[(k, N)], self.refl(N, self.count(xs, z, self.succ(k))))
    }
    pub(super) fn same_hit(&self, x: Term, y: Term, z: Term, e: Term) -> Term {
        let a = Var("a");
        self.poly(
            "congrArg",
            &[1, 1],
            &[A, N, x, y, self.lam(&[(a, A)], self.hit(a, z)), e],
        )
    }
    pub(super) fn miss(&self, xs: Term, i: Term, x: Term, k: Term, ne: Term) -> Term {
        let p = self.eq(N, k, i);
        let y = self.at(xs, k);
        let [v, e] = ["v", "equal"].map(Var);
        self.call(
            "Sequence.choice",
            &[
                A,
                p,
                self.call("Nat.decEq", &[k, i]),
                x,
                y,
                self.lam(&[(v, A)], self.eq(A, v, y)),
                self.lam(
                    &[(e, p)],
                    self.poly("False.elim", &[0], &[self.eq(A, x, y), self.at(ne, e)]),
                ),
                self.lam(&[(Var("_"), self.call("Not", &[p]))], self.refl(A, y)),
            ],
        )
    }

    pub(super) fn hit_at_self(
        &self,
        t: Term,
        p: Term,
        dec: Term,
        h: Term,
        x: Term,
        y: Term,
    ) -> Term {
        let [v, ne] = ["v", "ne"].map(Var);
        self.call(
            "Sequence.choice",
            &[
                t,
                p,
                dec,
                x,
                y,
                self.lam(&[(v, t)], self.eq(t, v, x)),
                self.lam(&[(Var("_"), p)], self.refl(t, x)),
                self.lam(
                    &[(ne, self.call("Not", &[p]))],
                    self.poly("False.elim", &[0], &[self.eq(t, y, x), self.at(ne, h)]),
                ),
            ],
        )
    }
}

// For a decidable p, prove Q(if p then x else y) by giving Q(x) under
// p and Q(y) under its negation. Eliminate the decision and then its
// reflected Boolean. This works even for an arbitrary element equality.
fn choice(b: &mut Builder) -> Result<()> {
    let [p, d, x, y, q, yes, no, bit, h] =
        ["p", "d", "x", "y", "Q", "yes", "no", "bit", "h"].map(Var);
    let decide = b.call("Decidable", &[p]);
    let goal = |decision| b.at(q, b.poly("ite", &[1], &[A, p, decision, x, y]));
    let motive = b.lam(&[(Var("w"), decide)], goal(Var("w")));
    let branch = b.pi(
        &[(h, b.call("Bool.Reflects", &[bit, p]))],
        goal(b.call("Decidable.intro", &[p, bit, h])),
    );
    let boolean = Global("Bool");
    let cases = b.poly(
        "Bool.rec",
        &[0],
        &[b.lam(&[(bit, boolean)], branch), no, yes],
    );
    b.thm(
        "Sequence.choice",
        &[
            (A, TYPE),
            (p, PROP),
            (d, decide),
            (x, A),
            (y, A),
            (q, b.arrow(A, PROP)),
            (yes, b.arrow(p, b.at(q, x))),
            (no, b.arrow(b.call("Not", &[p]), b.at(q, y))),
        ],
        goal(d),
        b.poly("Decidable.rec", &[0], &[p, motive, cases, d]),
    )
}

pub(super) fn declare(b: &mut Builder) -> Result<()> {
    choice(b)?;
    let [i, j, x, old, w, a, y, c, d, ha, hb] =
        ["i", "j", "x", "old", "w", "a", "b", "c", "d", "ha", "hb"].map(Var);
    let test = b.eq(N, j, i);
    let dec = b.call("Nat.decEq", &[j, i]);
    b.def(
        "Sequence.selectAfter",
        &[(A, TYPE), (i, N), (j, N), (x, A), (old, A)],
        A,
        b.poly("ite", &[1], &[A, test, dec, x, old]),
    )?;

    let keep = b.eq(A, b.call("Sequence.selectAfter", &[A, i, j, x, x]), x);
    b.thm(
        "Sequence.keep",
        &[(A, TYPE), (i, N), (j, N), (x, A)],
        keep,
        b.call(
            "Sequence.choice",
            &[
                A,
                test,
                dec,
                x,
                x,
                b.lam(&[(a, A)], b.eq(A, a, x)),
                b.lam(&[(Var("_"), test)], b.refl(A, x)),
                b.lam(&[(Var("_"), b.call("Not", &[test]))], b.refl(A, x)),
            ],
        ),
    )?;
    b.thm(
        "Sequence.unchanged",
        &[(i, N), (j, N), (x, N)],
        b.eq(N, b.call("Sequence.selectAfter", &[N, i, j, x, x]), x),
        b.call("Sequence.keep", &[N, i, j, x]),
    )?;
    let args = [(w, b.arrow(N, N)), (a, N), (y, N), (c, N), (d, N)];
    let sum = |x, y| b.add(b.at(w, x), b.at(w, y));
    b.def(
        "Sequence.balanced",
        &args,
        PROP,
        b.eq(N, sum(a, y), sum(c, d)),
    )?;
    for (name, rule, left, right) in [
        ("Sequence.parallel", "parallel", c, d),
        ("Sequence.crossed", "crossed", d, c),
    ] {
        let mut params = args.to_vec();
        params.extend([(ha, b.eq(N, a, left)), (hb, b.eq(N, y, right))]);
        b.thm(
            name,
            &params,
            b.call("Sequence.balanced", &[w, a, y, c, d]),
            b.call(rule, &[w, a, y, c, d, ha, hb]),
        )?;
    }

    let [xs, k, z, acc] = ["xs", "k", "z", "acc"].map(Var);
    b.def(
        "Sequence.put",
        &[(A, TYPE), (xs, b.arr()), (i, N), (x, A), (k, N)],
        A,
        b.call("Sequence.selectAfter", &[A, i, k, x, b.at(xs, k)]),
    )?;
    b.def(
        "Sequence.swap",
        &[(A, TYPE), (xs, b.arr()), (i, N), (j, N)],
        b.arr(),
        b.put(b.put(xs, i, b.at(xs, j)), j, b.at(xs, i)),
    )?;
    b.def(
        "Sequence.hit",
        &[(A, TYPE), b.dec(), (x, A), (z, A)],
        N,
        b.poly(
            "ite",
            &[1],
            &[N, b.eq(A, x, z), b.app(DEC, &[x, z]), Num(1), Num(0)],
        ),
    )?;
    let step = b.lam(&[(k, N), (acc, N)], b.add(acc, b.hit(b.at(xs, k), z)));
    b.def(
        "Sequence.count",
        &[(A, TYPE), b.dec(), (xs, b.arr()), (z, A)],
        b.arrow(N, N),
        b.poly("Nat.rec", &[1], &[b.lam(&[(k, N)], N), Num(0), step]),
    )?;
    write(b)?;
    swap(b)
}

fn write(b: &mut Builder) -> Result<()> {
    let [xs, z, x, i, n, h, k, lt] = ["xs", "z", "x", "i", "n", "h", "k", "lt"].map(Var);
    let ys = b.put(xs, i, x);
    let [s, t] = [xs, ys].map(|a| b.counts(a, z));
    let [u, v] = [xs, ys].map(|a| b.increments(a, z));
    let [step_s, step_t] = [xs, ys].map(|a| b.step(a, z));
    let args = [
        (A, TYPE),
        b.dec(),
        (xs, b.arr()),
        (z, A),
        (x, A),
        (i, N),
        (n, N),
    ];
    let unchanged = |bound, rule| {
        let e = b.miss(xs, i, x, k, b.call(rule, &[k, i, lt]));
        b.lam(
            &[(k, N), (lt, bound)],
            b.same_hit(b.at(ys, k), b.at(xs, k), z, e),
        )
    };
    let left = unchanged(b.lt(k, i), "distinct_indices");
    let right = unchanged(b.lt(i, k), "distinct_reverse");
    let mut params = args.to_vec();
    params.push((h, b.le(n, i)));
    b.thm(
        "Sequence.count_before",
        &params,
        b.eq(N, b.at(t, n), b.at(s, n)),
        b.call(
            "before_write",
            &[s, t, u, v, i, b.refl(N, Num(0)), step_s, step_t, left, n, h],
        ),
    )?;

    let start = b.call(
        "Sequence.count_before",
        &[A, DEC, xs, z, x, i, i, b.call("Nat.le_refl", &[i])],
    );
    let stored = b.hit_at_self(
        A,
        b.eq(N, i, i),
        b.call("Nat.decEq", &[i, i]),
        b.refl(N, i),
        x,
        b.at(xs, i),
    );
    let write = b.same_hit(b.at(ys, i), x, z, stored);
    let mut params = args.to_vec();
    params.push((h, b.lt(i, n)));
    b.thm(
        "Sequence.count_put",
        &params,
        b.eq(
            N,
            b.add(b.at(t, n), b.hit(b.at(xs, i), z)),
            b.add(b.at(s, n), b.hit(x, z)),
        ),
        b.call(
            "after_write",
            &[
                s,
                t,
                u,
                v,
                i,
                b.hit(x, z),
                start,
                write,
                step_s,
                step_t,
                right,
                n,
                h,
            ],
        ),
    )
}

fn swap(b: &mut Builder) -> Result<()> {
    let [xs, ys, i, j, n, z, hi, hj] = ["xs", "ys", "i", "j", "n", "z", "hi", "hj"].map(Var);
    let args = [(i, N), (j, N), (n, N), (hi, b.lt(i, n)), (hj, b.lt(j, n))];
    let a = b.at(xs, i);
    let x = b.at(xs, j);
    let mid = b.put(xs, i, x);
    let last = b.swap(xs, i, j);
    let first = b.call("Sequence.count_put", &[A, DEC, xs, z, x, i, n, hi]);
    let second = b.call("Sequence.count_put", &[A, DEC, mid, z, a, j, n, hj]);
    let keep = b.same_hit(b.at(mid, j), x, z, b.call("Sequence.keep", &[A, i, j, x]));
    let mut params = vec![(A, TYPE), b.dec(), (xs, b.arr()), (z, A)];
    params.extend(args);
    let [s, t, r] = [xs, mid, last].map(|arr| b.count(arr, z, n));
    b.thm(
        "Sequence.count_swap",
        &params,
        b.eq(N, r, s),
        b.call(
            "two_writes",
            &[
                s,
                t,
                r,
                b.hit(a, z),
                b.hit(x, z),
                b.hit(b.at(mid, j), z),
                first,
                second,
                keep,
            ],
        ),
    )?;
    b.def(
        "Sequence.permutation",
        &[(A, TYPE), b.dec(), (xs, b.arr()), (ys, b.arr()), (n, N)],
        PROP,
        b.pi(&[(z, A)], b.eq(N, s, b.count(ys, z, n))),
    )?;
    params.remove(3);
    b.thm(
        "Sequence.permute",
        &params,
        b.perm(xs, last, n),
        b.lam(
            &[(z, A)],
            b.symm(
                N,
                r,
                s,
                b.call("Sequence.count_swap", &[A, DEC, xs, z, i, j, n, hi, hj]),
            ),
        ),
    )
}
