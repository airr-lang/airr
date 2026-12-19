# Raise a real number to a natural power

[Core setup](../README.md#setup) · [Glossary](../glossary.md#nat-and-real) · Review [exact real arithmetic](29-real-numbers.md) and [induction](15-induction.md). [Import Mathlib](29-real-numbers.md#import-mathlib) for checks. Goal queries require the [offline package](29-real-numbers.md#query-a-real-goal).

In [repeated squaring](26-squaring.md) the base was a natural number. Example 6.3.2 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([license](https://djvelleman.github.io/HTPIwL/#license)) asks for the exponent law for **every real base**. That includes negative numbers and zero.

In `Real::pow(a, m + n)`, a is real and the exponent is natural. Fix a and m. Induct on n. At zero, the right side ends in a factor of one. At the next exponent, pull out one factor a on each side and reassociate the product.

`work/realpow.airr`

```rust
use mathlib::Real

proof fn Example_6_3_2(a: Real, m: Nat)
    ensures forall |n: Nat|
        Real::pow(a, m + n) == Real::pow(a, m) * Real::pow(a, n)
by {
    intro(n)
    induction(n) {
        zero => {
            rw(Nat::add_zero(m), Real::pow_zero(a), Real::mul_one(Real::pow(a, m)))
        },
        succ(k, ih) => {
            rw(Nat::add_succ(m, k), Real::pow_succ(a, m + k), ih,
                Real::pow_succ(a, k), Real::mul_assoc(Real::pow(a, m), Real::pow(a, k), a))
        },
    }
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/realpow.airr
airr query goal work/realpow.airr:13:13 --json
```

At line 13 the left exponent is `m + Nat::succ(k)`. The hypothesis `ih` only knows about `m + k`. The first rewrite moves the successor outside the sum. The second peels off the last factor. Now `ih` matches.

Try changing m to type `Real`. The exponent still requires a natural number, so the checker rejects the sum. Restore `m: Nat`. The proof uses the same three axioms as the [previous page](29-real-numbers.md).

## Reuse the proof from airr_math_with_lean

The [real number extension](../../airr_math_with_lean/src/Mathlib/Basic/Real/Basic.airr) specializes the [monoid power law](../topics/airr-math.md#reuse-power-and-sum-laws) to real multiplication. Add this line under `[dependencies]` in `work/AirR.toml`, keeping the existing `mathlib` entry.

```toml
airr_math_with_lean = { path = "../airr_math_with_lean", features = ["real"] }
```

Take both exponents equal to k. The last argument of `pow_add` selects k for the universally quantified n.

`work/double.airr`

```rust
use mathlib::Real
use airr_math_with_lean::Real::pow_add

proof fn square_power(x: Real, k: Nat)
    ensures Real::pow(x, k + k) == Real::pow(x, k) * Real::pow(x, k)
by { exact(pow_add(x, k, k)) }
```

```sh
airr check --offline --proof-report work/double.airr
```

Look for checked reports for `square_power` and `airr_math_with_lean.Mathlib.Basic.Real.Basic.pow_add`. The root project chooses the Mathlib source and the axiom policy.

## Use the same power law for real bases

To share the generic proof with [natural and integer bases](../topics/airr-math.md#split-a-power-of-an-arbitrary-integer),
keep the two dependencies above and add the base package under `[dependencies]`.

```toml
airr_math = { path = "../airr_math" }
```

`work/monoid-real.airr`

```rust
use mathlib::Real
use airr_math::pow_add
use airr_math_with_lean::Real::instMonoid

proof fn client(a: Real, m: Nat, n: Nat)
    ensures Real::pow(a, m + n) == Real::pow(a, m) * Real::pow(a, n)
by { exact(pow_add(a, m, n)) }
```

```sh
airr check --offline --proof-report work/monoid-real.airr
```

The import of `Real::instMonoid` supplies the five real multiplication and
power laws. The generic proof stays in `airr_math`. The report for `client`
includes `Classical.choice`, `Quot.sound` and `propext` from the real library.

Next, [bound a power by a linear expression](31-bernoulli.md).
