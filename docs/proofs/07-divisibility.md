# How do I prove that divisibility is transitive?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#witness) · Start with [witnesses](03-quantifiers.md) and [rewriting equalities](06-set-equality.md). All six AirR proofs run offline. The last two examples check Lean proofs. Only the real-number example needs Mathlib. The goal queries need the `query` feature.

If a divides b and b divides c, why does a divide c? Theorem 3.3.7 in section 3.7 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap3.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) asks this about **integers**. Here `Int` denotes mathematical integers. Their products and sums have no machine word limit.

## See the factor inside a divisibility proof

Write “a divides b” as `exists |m: Int| b == a * m`. The witness m is the factor that takes us from a to b. For a first example, show that a divides the product a times b.

`work/fact.airr`

```rust
proof fn factor(a: Int, b: Int)
    ensures exists |k: Int| a * b == a * k
by {
    apply(Exists::intro, b)
    exact(Eq::refl(a * b))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/fact.airr
```

```sh
airr query goal work/fact.airr:5:5 --json
```

The witness b leaves `(a * b) == (a * b)`. Reflexivity proves it. This works even if a is zero. There is no division operation here.

## Combine two known factors

Suppose we know the actual factors m and n. Rewriting `c` with `hn` gives `b * n`. Rewriting `b` with `hm` gives `(a * m) * n`. Associativity moves the parentheses.

`work/prod.airr`

```rust
proof fn productWitness(a: Int, b: Int, c: Int, m: Int, n: Int)
    requires hm: b == a * m
    requires hn: c == b * n
    ensures c == a * (m * n)
by {
    rw(hn, hm, Int::mul_assoc(a, m, n))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/prod.airr
```

The report lists `"used":["propext"]`. The pinned proof of `Int::mul_assoc` uses that axiom. Try removing the last rule from `rw`. The two sides have the same factors with different groupings. Restore the rule to finish the proof.

## Prove Theorem 3.3.7

Put the three integers in the parameter list and name the two premises with `requires`. We only know that the factors exist. Open the two witnesses in turn, choose their product and reuse the three rewrites.

`work/divides.airr`

```rust
proof fn Theorem_3_3_7(a: Int, b: Int, c: Int)
    requires ab: exists |m: Int| b == a * m
    requires bc: exists |n: Int| c == b * n
    ensures exists |k: Int| c == a * k
by {
    apply(Exists::elim, ab)
    intro(m)
    intro(hm)
    apply(Exists::elim, bc)
    intro(n)
    intro(hn)
    apply(Exists::intro, m * n)
    rw(hn, hm, Int::mul_assoc(a, m, n))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/divides.airr
```

Try `n * m` in `apply(Exists::intro, m * n)`. It is also a valid witness, but the proof now stops at `(a * (m * n)) == (a * (n * m))`. Either restore `m * n` or add `Int::mul_comm(m, n)` at the end of the `rw` arguments.

## Change the question to a sum

Exercise 3.3.18a asks you to show that if a divides both b and c, it divides their sum. Suppose b equals a times m and c equals a times n. Choose the sum of the factors, then use the distributive law.

`work/intsum.airr`

```rust
proof fn Exercise_3_3_18a(a: Int, b: Int, c: Int)
    requires ab: exists |m: Int| b == a * m
    requires ac: exists |n: Int| c == a * n
    ensures exists |k: Int| b + c == a * k
by {
    apply(Exists::elim, ab)
    intro(m)
    intro(hm)
    apply(Exists::elim, ac)
    intro(n)
    intro(hn)
    apply(Exists::intro, m + n)
    rw(hm, hn, Int::mul_add(a, m, n))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/intsum.airr
```

The report traces `propext` to `Int::mul_add`. Now try the same argument over **natural numbers**. The rule `Nat::mul_add` works under the strict policy.

`work/divsum.airr`

```rust
proof fn dividesSum(a: Nat, b: Nat, c: Nat)
    requires ab: exists |m: Nat| b == a * m
    requires ac: exists |n: Nat| c == a * n
    ensures exists |k: Nat| b + c == a * k
by {
    apply(Exists::elim, ab)
    intro(m)
    intro(hm)
    apply(Exists::elim, ac)
    intro(n)
    intro(hn)
    apply(Exists::intro, m + n)
    rw(hm, hn, Nat::mul_add(a, m, n))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/divsum.airr
```

```sh
airr query goal work/divsum.airr:13:5 --json
```

The goal is `(b + c) == (a * (m + n))`. Replacing the two summands gives `a * m + a * n`. Distribute on the right and the sides agree. The report has `"used":[]`.

## Keep the factor when scaling both numbers

[Chapter 7](https://djvelleman.github.io/HTPIwL/Chap7.html), Lemma 7.1.10a, asks what happens when you multiply both numbers by n. If b equals a times m, then n times b equals (n times a) times m. The same factor works.

`work/scale.airr`

```rust
proof fn Lemma_7_1_10a(a: Nat, b: Nat, n: Nat)
    requires ab: exists |m: Nat| b == a * m
    ensures exists |k: Nat| n * b == (n * a) * k
by {
    apply(Exists::elim, ab)
    intro(m)
    intro(hm)
    apply(Exists::intro, m)
    rw(hm, Nat::mul_assoc(n, a, m))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/scale.airr
```

The witness is still m even when n is zero. The library proof of `Nat::mul_assoc` uses `propext`, so this last command explicitly selects the compatible policy.

## Optional imports from Lean

The next two examples use Lean to write the proofs and AirR's kernel to verify the exported theorems and their dependencies. Use the [Lean toolchain](../../BUILD.md#lean). Run the commands from the AirR source root and save the files under `work`.

### When do two factors give six?

Theorem 3.4.7 says that an integer is divisible by six exactly when it is divisible by both two and three. For the reverse direction, suppose n equals 2j and also 3k. Choose **j − k**. Multiplying it by six gives 3(2j) − 2(3k), which equals 3n − 2n, or n.

`work/Six.lean`

```lean
import Init

theorem Theorem_3_4_7 : ∀ n : Int, 6 ∣ n ↔ 2 ∣ n ∧ 3 ∣ n := by
  intro n
  have h23 : (2 : Int) * 3 = 6 := by decide
  have h32 : (3 : Int) * 2 = 6 := by decide
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨⟨3 * m, by rw [hm, ← Int.mul_assoc, h23]⟩,
           ⟨2 * m, by rw [hm, ← Int.mul_assoc, h32]⟩⟩
  · rintro ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    refine ⟨j - k, ?_⟩
    rw [Int.mul_sub, ← h32, Int.mul_assoc, ← hj, h32, ← h23, Int.mul_assoc,
        ← hk, ← Int.sub_mul, show (3 : Int) - 2 = 1 by decide, Int.one_mul]
```

```sh
cargo build --locked --offline -p airr-proof-ir --bin airr-proof-ir
(
  cd work || exit 1
  export LEAN_PATH="$PWD"
  lean -o Six.olean Six.lean &&
    leanexport Six -- Theorem_3_4_7 > six.ndjson
) &&
target/debug/airr-proof-ir --check work/six.ndjson Theorem_3_4_7 \
  --proof-library --depth 256 --proof-axioms=lean-compatible --proof-report
```

Expect `"status":"checked"` and `"used":["propext"]`. The report traces the axiom to multiplication on integers.

### What does x ≤ x² tell us about x?

Example 3.5.4 in section 3.7 asks a question about real numbers. Given x ≤ x², show that x ≤ 0 or 1 ≤ x. The first case is immediate. If x is positive, write the hypothesis as 1 · x ≤ x · x and cancel the positive factor on the right.

This example uses Mathlib's ordered field of real numbers. It was checked with Mathlib revision `1748a5294ba31904ea733d2a355efc95074b5fa3`.

`work/Real.lean`

```lean
import Mathlib.Basic.Real.Basic

theorem Example_3_5_4 (x : Real) (h1 : x ≤ x ^ 2) : x ≤ 0 ∨ 1 ≤ x := by
  apply Or.imp_right _ (le_or_gt x 0)
  intro positive
  have bound : 1 * x ≤ x * x := by
    rw [one_mul, ← pow_two]
    exact h1
  exact le_of_mul_le_mul_right bound positive
```

Set `MATHLIB` to the absolute path of the Mathlib checkout. Run these commands from the AirR source root.

```sh
cargo build --locked --offline -p airr-proof-ir --bin airr-proof-ir
mathlib_path=$(cd "$MATHLIB" && lake env printenv LEAN_PATH) &&
(
  cd work || exit 1
  export LEAN_PATH="$PWD:$mathlib_path"
  lean -o Real.olean Real.lean &&
    leanexport Real -- Example_3_5_4 > real.ndjson
) &&
target/debug/airr-proof-ir --check work/real.ndjson Example_3_5_4 \
  --proof-library --depth 256 --proof-axioms=lean-compatible --proof-report
```

Expect `"status":"checked"` and `"used":["Classical.choice","Quot.sound","propext"]`. Read the paths in the report to see how the ordering on the reals brings in these axioms. You can also [prove this directly in AirR](29-real-numbers.md) by importing Mathlib from your Lake project.

Next, [reverse and compose relations](08-relations.md).
