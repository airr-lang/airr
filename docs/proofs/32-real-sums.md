# Take a constant outside a finite sum

[Core setup](../README.md#setup) · [Glossary](../glossary.md#nat-and-real) · Review [function witnesses](14-function-witnesses.md) and [real arithmetic](29-real-numbers.md). [Import Mathlib](29-real-numbers.md#import-mathlib) for checks. Goal queries require the [offline package](29-real-numbers.md#query-a-real-goal).

Exercise 6.3.7b of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([license](https://djvelleman.github.io/HTPIwL/#license)) asks whether scaling every entry gives the same answer as scaling their sum. Prove this for any real constant c and any sequence f of real numbers.

The term `Real::sum_from_zero(f, n)` adds **n + 1 terms**, starting at f(0) and ending at f(n). At n = 0 there is one term. At the next index, separate the last entry. The hypothesis handles the earlier entries. Distributivity combines the two products.

`work/realsum.airr`

```rust
use mathlib::Real

proof fn Exercise_6_3_7b(f: fn(Nat) -> Real, c: Real)
    ensures forall |n: Nat|
        Real::sum_from_zero(|i| c * f(i), n) == c * Real::sum_from_zero(f, n)
by {
    intro(n)
    induction(n) {
        zero => {
            rw(Real::sum_from_zero_base(|i| c * f(i)), Real::sum_from_zero_base(f))
        },
        succ(k, ih) => {
            rw(Real::sum_from_zero_step(|i| c * f(i), k), ih)
            rw(Real::sum_from_zero_step(f, k),
                Real::mul_add(c, Real::sum_from_zero(f, k), f(Nat::succ(k))))
        },
    }
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/realsum.airr
airr query goal work/realsum.airr:13:13 --json
```

At line 13 the upper index is `Nat::succ(k)`. The local `ih` stops at k. In the query, `#0` is the generated name for the input i in `|i| c * f(i)`. The checker uses `Classical.choice`, `Quot.sound` and `propext`.

Try changing the last argument to `Real::mul_add` from `f(Nat::succ(k))` to `f(k)`. The rewrite fails because the newly added term has index k + 1. Restore the original argument.
