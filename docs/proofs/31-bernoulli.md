# Prove Bernoulli's inequality

[Core setup](../README.md#setup) · [Glossary](../glossary.md#induction) · Review [real powers](30-real-powers.md). [Import Mathlib](29-real-numbers.md#import-mathlib) for checks. Goal queries require the [offline package](29-real-numbers.md#query-a-real-goal).

Example 6.3.4 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([license](https://djvelleman.github.io/HTPIwL/#license)) asks why (1 + x)ⁿ is at least 1 + nx whenever x > −1 and n is natural. For x = −½ and n = 2 the sides are ¼ and 0. The sign of x alone cannot justify multiplying an inequality by x.

## Find the extra term

The hypothesis lets us multiply by **1 + x**, which is positive. Multiplying the lower bound at k gives

```text
(1 + kx)(1 + x) = 1 + (k + 1)x + kx².
```

The last term is nonnegative, even when x is negative. Build the proof from the smaller side. Add that term, put the product back together and use the induction hypothesis.

The index k has two roles. It stays a `Nat` in an exponent. Use `Real::ofNat(k)` to multiply it by x. The rule `Real::ofNat_succ` converts the next index to the real value k + 1.

`work/bernoulli.airr`

```rust
use mathlib::Real

proof fn Example_6_3_4(x: Real)
    requires above: -1 < x
    ensures forall |n: Nat|
        1 + Real::ofNat(n) * x <= Real::pow(1 + x, n)
by {
    intro(n)
    induction(n) {
        zero => {
            rw(Real::pow_zero(1 + x), Real::zero_mul(x), Real::add_zero(1))
            exact(Real::le_refl(1))
        },
        succ(k, ih) => {
            positive: 0 <= 1 + x := Real::le_of_lt(Real::pos_add_of_neg_lt(above))
            extra: 0 <= Real::ofNat(k) * (x * x) :=
                Real::mul_nonneg(Real::ofNat_nonneg(k), Real::sq_nonneg(x))

            rw(Real::pow_succ(1 + x, k), Real::ofNat_succ(k))
            apply(Real::le_trans, Real::le_add_of_nonneg_right(
                1 + (Real::ofNat(k) + 1) * x, extra))

            rw(Real::add_mul(Real::ofNat(k), 1, x), Real::one_mul(x))
            rw(Real::add_assoc(1, Real::ofNat(k) * x, x).symm())
            rw(Real::mul_assoc(Real::ofNat(k), x, x).symm())
            rw(Real::add_assoc(1 + Real::ofNat(k) * x, x, Real::ofNat(k) * x * x))
            rw(Real::one_add_mul(Real::ofNat(k) * x, x).symm())
            rw(Real::mul_one_add(1 + Real::ofNat(k) * x, x).symm())
            exact(Real::mul_le_mul_of_nonneg_right(ih, positive))
        },
    }
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/bernoulli.airr
airr query goal work/bernoulli.airr:29:13 --json
```

At line 29 both sides end in the factor `1 + x`. The local `positive` provides the nonnegative multiplier required by the last rule. The report lists `Classical.choice`, `Quot.sound` and `propext`.

Try replacing `Real::ofNat(n) * x` by `n * x`. The index needs an explicit conversion. Restore it. To see the role of the square, remove `extra` and its proof. The first use of transitivity then lacks its justification. Restore both lines.

## Allow a negative base

With the [airr_math_with_lean dependency](30-real-powers.md#reuse-the-proof-from-airr_math_with_lean),
you can weaken the premise to `-2 <= x`. At the endpoint the base is −1.

`work/endpoint.airr`

```rust
use mathlib::Real
use airr_math_with_lean::Real::one_add_mul_le_pow

proof fn endpoint(n: Nat)
    ensures 1 + Real::ofNat(n) * (-2) <= Real::pow(1 + (-2), n)
by { exact(one_add_mul_le_pow(-2, Real::le_refl(-2), n)) }
```

```sh
airr check --offline --proof-report work/endpoint.airr
```

The [same proof works for integers](../topics/airr-math.md#bound-a-power-with-a-negative-base).
Write L(k) = 1 + kx. Advancing two steps gives

```text
L(k)(1 + x)² = L(k + 2) + x² + kx²(2 + x).
```

The two extra terms are nonnegative when x ≥ −2. The square on the left
preserves the induction hypothesis. Starting at 0 and 1 covers both parities.

Next, [take a constant outside a finite sum](32-real-sums.md).
