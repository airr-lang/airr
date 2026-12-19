# Reason about a real number

[Core setup](../README.md#setup) · [Glossary](../glossary.md#lean) · Review [case splits](02-connectives.md). Pages 29–32 use [Mathlib](../topics/lean.md#use-mathlib-from-your-lake-project).

## Import Mathlib

For command-line checks, use a trusted Lake project that has Mathlib. The examples were checked with Lean 4.37.0-rc2 and Mathlib revision `1748a5294ba31904ea733d2a355efc95074b5fa3`. Set `lake` to the project path relative to `work/AirR.toml`. A Mathlib checkout itself works too.

`work/AirR.toml`

```toml
[proof]
axioms = "lean-compatible"

[dependencies]
mathlib = { lake = "lean", module = "Mathlib.Basic.Real.Basic" }
```

Each example imports `mathlib::Real` in the root file. AirR uses the project's Lean toolchain and the [bindings in airr_math_with_lean](../../airr_math_with_lean/AirRReal.lean) to specialize Mathlib operations to real numbers. The proof checker verifies the dependencies of each theorem. You need no separate setup command for real numbers.

The first check may need network access to fetch Lake dependencies. In that case run it once without `--offline`. For `airr query goal`, use the [offline package](#query-a-real-goal) below. Editor queries cannot run Lake.

## Exact arithmetic in proofs

A proof parameter of type `Real` ranges over Mathlib's mathematical real numbers. Addition, subtraction, multiplication and division have their mathematical meaning. As in Mathlib, division by zero gives zero. A runtime `f64` still has floating-point rounding, infinities and NaNs. An identity about `Real` gives no guarantee about a floating-point calculation.

Try proving that dividing x by one and subtracting x gives zero, even under two negations.

`work/realops.airr`

```rust
use mathlib::Real

proof fn operations(x: Real)
    ensures -(-(x / 1 - x)) == 0
by { rw(Real::neg_neg(x / 1 - x), Real::div_one(x), Real::sub_self(x)) }
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/realops.airr
```

Checking a real number proof can take longer than checking a natural number proof. Look for `"direct":[]` and `"used":["Classical.choice","Quot.sound","propext"]`. The real number construction and its lemmas depend on these axioms. Strict mode rejects the proof.

## Can x lie between zero and one?

Example 3.5.4 from [Chapter 3](https://djvelleman.github.io/HTPIwL/Chap3.html) of Daniel J. Velleman's *How To Prove It with Lean* ([license](https://djvelleman.github.io/HTPIwL/#license)) assumes x ≤ x². Earlier we [checked a Lean proof](07-divisibility.md). Here we construct the proof in AirR.

Split first at zero and then at one. Only the open interval remains. If 0 < x < 1, multiplying x < 1 by the positive x gives x · x < x · 1. This contradicts the assumption.

`work/realbound.airr`

```rust
use mathlib::Real

proof fn Example_3_5_4(x: Real)
    requires bound: x <= Real::pow(x, 2)
    ensures x <= 0 || 1 <= x
by {
    apply(Or::elim, Real::le_or_gt(x, 0))
    intro(nonpositive)
    exact(Or::inl(nonpositive))
    intro(positive)
    apply(Or::elim, Real::le_or_gt(1, x))
    intro(large)
    exact(Or::inr(large))
    intro(small)
    apply(False::elim)
    apply(Real::not_lt_of_ge, bound)
    rw(Real::pow_two(x))
    smaller: x * x < x * 1 := Real::mul_lt_mul_of_pos_left(small, positive)
    exact(Real::lt_of_lt_of_eq(smaller, Real::mul_one(x)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/realbound.airr
```

## Query a real goal

If you want to inspect goals or check without Lean, use the standard [offline proof package](../topics/lean.md#use-an-offline-mathlib-package) format. You can skip this section for command-line checks with Lake.

To build a local index, set `MATHLIB` to the absolute path of your prepared Lake project and put its `lean` and `leanexport` on `PATH`. From the AirR source root run

```sh
cargo build --locked --offline -p airr-proof-ir --bin airr-proof-ir
mathlib_path=$(cd "$MATHLIB" && lake env printenv LEAN_PATH) &&
(
  set -e
  mkdir -p work/mathlib
  cd work/mathlib
  cp ../../airr_math_with_lean/AirRReal.lean .
  export LEAN_PATH="$PWD:$mathlib_path"
  lean -o AirRReal.olean AirRReal.lean
  roots=../../airr_math_with_lean/real_roots.txt
  leanexport AirRReal -- $(cat "$roots") > library.ndjson
  ../../target/debug/airr-proof-ir --bundle library.airpi --max-bytes 8388608 \
    --module AirRReal library.ndjson $(awk '{print "--export", $1}' "$roots")
)
```

Keep the index and its fragments together. Replace just the `mathlib` dependency in `work/AirR.toml` with

```toml
mathlib = { path = "mathlib/library.airpi" }
```

The AirR files stay the same. Run the following query with the `query` feature enabled.

```sh
airr query goal work/realbound.airr:16:5 --json
```

At line 16 the goal is `False`. Find `0 < x` and `x < 1` in the locals. The last line uses `Real::lt_of_lt_of_eq` to replace only the upper bound. Try `exact(smaller)` there. It leaves `x * 1` where the goal expects x. Restore the last line.

Next, [prove the exponent law for a real base](30-real-powers.md).
