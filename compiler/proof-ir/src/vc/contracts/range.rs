//! The induction over even numerators lives in RangeCost.airr. Its predicate
//! quantifies over *every* valid fuel, since division decreases the numerator
//! by two but decreases the fuel by only one.
use super::*;

pub(super) fn declare(b: &mut Builder) -> Result<()> {
    half(b)?;
    let [k, c, n, base, step, acc] = ["k", "C", "n", "base", "step", "acc"].map(Var);
    let series = b.arrow(N, N);
    let start = b.eq(N, b.at(c, Num(0)), Num(0));
    let next = b.pi(&[(k, N)], b.eq(N, b.at(c, b.succ(k)), b.add(b.at(c, k), k)));
    let pred = b.lam(&[(k, N)], b.call("Nat.sub", &[k, Num(1)]));
    let prev = b.lam(&[(k, N)], b.refl(N, k));
    let args = [(c, series), (base, start), (step, next), (n, N)];
    b.thm(
        "RangeCost.closed",
        &args,
        b.eq(N, b.at(c, n), triangle(b, n)),
        b.call(
            "closed_sum",
            &[
                c,
                pred,
                base,
                step,
                b.refl(N, Num(0)),
                prev,
                Global("RangeCost.half"),
                n,
            ],
        ),
    )?;

    let sum = Global("RangeCost.rangeSum");
    let add_index = b.lam(&[(k, N), (acc, N)], b.add(acc, k));
    b.def(
        "RangeCost.rangeSum",
        &[],
        series,
        b.poly("Nat.rec", &[1], &[b.lam(&[(k, N)], N), Num(0), add_index]),
    )?;
    let zero = b.refl(N, Num(0));
    let index = Var("index");
    let succ = b.lam(&[(index, N)], b.refl(N, b.at(sum, b.succ(index))));
    b.thm(
        "RangeCost.sum",
        &[(n, N)],
        b.eq(N, b.at(sum, n), triangle(b, n)),
        b.call("RangeCost.closed", &[sum, zero, succ, n]),
    )?;

    for (exact, proposition, rule, induction) in [
        (
            true,
            "RangeCost.Exact",
            "RangeCost.exactRange",
            "scaled_sum",
        ),
        (
            false,
            "RangeCost.Upper",
            "RangeCost.upperRange",
            "upper_sum",
        ),
    ] {
        let [rate, total, i, t] = ["rate", "total", "i", "t"].map(Var);
        let rel = |x, y| if exact { b.eq(N, x, y) } else { b.le(x, y) };
        let charge = |a, x| b.call("Nat.mul", &[a, x]);
        let step_ty = |a| {
            b.pi(
                &[(i, N)],
                rel(b.at(c, b.succ(i)), b.add(b.at(c, i), charge(a, i))),
            )
        };
        let premises = |a| [(c, series), (base, start), (step, step_ty(a)), (n, N)];
        let ty = b.pi(
            &premises(rate),
            rel(b.at(c, n), charge(total, triangle(b, n))),
        );
        let motive = b.lam(
            &[(t, N), (Var("_"), b.eq(N, b.at(sum, n), t))],
            rel(b.at(c, n), charge(k, t)),
        );
        let binders = premises(k);
        b.def(proposition, &[(rate, N), (total, N)], PROP, ty)?;
        let scaled = b.call(induction, &[k, sum, c, zero, succ, base, step, n]);
        let value = b.poly(
            "Eq.rec",
            &[0, 1],
            &[
                N,
                b.at(sum, n),
                motive,
                scaled,
                triangle(b, n),
                b.at(Global("RangeCost.sum"), n),
            ],
        );
        b.thm(
            rule,
            &[(k, N)],
            b.call(proposition, &[k, k]),
            b.lam(&binders, value),
        )?;
    }
    Ok(())
}

fn triangle(b: &Builder, n: Term) -> Term {
    let pred = b.call("Nat.sub", &[n, Num(1)]);
    b.call("Nat.div", &[b.call("Nat.mul", &[n, pred]), Num(2)])
}

fn quotient(b: &Builder, f: Term, x: Term, h: Term) -> Term {
    b.call(
        "Nat.div.go",
        &[Num(2), b.call("Nat.zero_lt_succ", &[Num(1)]), f, x, h],
    )
}

fn half(b: &mut Builder) -> Result<()> {
    let [x, k, f, h, ih] = ["x", "k", "f", "h", "ih"].map(Var);
    let predicate = |x, k| b.pi(&[(f, N), (h, b.lt(x, f))], b.eq(N, quotient(b, f, x, h), k));
    let p = b.lam(&[(x, N), (k, N)], predicate(x, k));
    let zero = by_fuel(b, Num(0), Num(0), b.refl(N, Num(0)));

    // succ (succ x) < succ f implies x < f. After a single unfolding
    // of div.go, applying succ to the smaller quotient finishes this case.
    let bound = b.call("shrink_fuel", &[x, f, h]);
    let recursive = b.poly(
        "congrArg",
        &[1, 1],
        &[
            N,
            N,
            quotient(b, f, x, bound),
            k,
            Global("Nat.succ"),
            b.app(ih, &[f, bound]),
        ],
    );
    let step = b.lam(
        &[(x, N), (k, N), (ih, predicate(x, k))],
        by_fuel(b, b.succ(b.succ(x)), b.succ(k), recursive),
    );
    let k = Var("n");
    let double = b.add(k, k);
    b.thm(
        "RangeCost.evenGo",
        &[(k, N)],
        predicate(double, k),
        b.call("even_induction", &[p, zero, step, k]),
    )?;
    b.thm(
        "RangeCost.half",
        &[(k, N)],
        b.eq(N, b.call("Nat.div", &[double, Num(2)]), k),
        b.call(
            "RangeCost.evenGo",
            &[k, b.succ(double), b.call("Nat.le_refl", &[b.succ(double)])],
        ),
    )
}

// Cases on fuel, with the fuel bound in the motive. Zero fuel is impossible.
fn by_fuel(b: &Builder, x: Term, k: Term, step: Term) -> Term {
    let [f, h] = ["f", "h"].map(Var);
    let goal = |fuel| b.eq(N, quotient(b, fuel, x, h), k);
    let motive = b.lam(&[(f, N)], b.pi(&[(h, b.lt(x, f))], goal(f)));
    let zero = b.lam(
        &[(h, b.lt(x, Num(0)))],
        b.poly(
            "False.elim",
            &[0],
            &[goal(Num(0)), b.call("Nat.not_lt_zero", &[x, h])],
        ),
    );
    let succ = b.lam(
        &[
            (f, N),
            (Var("_"), b.pi(&[(h, b.lt(x, f))], goal(f))),
            (h, b.lt(x, b.succ(f))),
        ],
        step,
    );
    b.poly("Nat.rec", &[0], &[motive, zero, succ])
}

// Separate the measured step (in the premise) from the proposed coefficient
// (in the conclusion). The proof can use only the measured value.
pub(in crate::vc) fn instantiate(
    rate: super::super::RangeCost,
    proposed: super::super::RangeCost,
    may_stop: bool,
) -> Result<Pending> {
    let mut b = Builder::new(fresh(costs()?));
    for (root, upper, k, total) in [
        ("vcComparisons", may_stop, rate.exact, proposed.exact),
        ("vcSwaps", true, rate.upper, proposed.upper),
    ] {
        let (relation, rule) = if upper {
            ("RangeCost.Upper", "RangeCost.upperRange")
        } else {
            ("RangeCost.Exact", "RangeCost.exactRange")
        };
        b.thm(
            root,
            &[],
            b.call(relation, &[Num(k), Num(total)]),
            b.call(rule, &[Num(k)]),
        )?;
    }
    Ok(b.env)
}
