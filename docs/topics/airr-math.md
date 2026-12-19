# Reuse proofs and tactics from airr_math

Start with the [core build](../README.md#setup) and a fresh `work` directory.
The `airr_math` package works offline with no Lean installation or Mathlib project.
Its proofs and [tactics](../glossary.md#tactic) pass the strict axiom policy.
The optional `airr_math_with_lean` package provides [integer and fraction proofs](#expand-a-square-over-integers),
[division](#divide-natural-numbers), [congruences](#combine-congruences)
and [real numbers](../proofs/30-real-powers.md#reuse-the-proof-from-airr_math_with_lean).

`work/AirR.toml`

```toml
[package]
name = "bounds"
version = "0.1.0"

[dependencies]
airr_math = { path = "../airr_math" }

[proof]
axioms = "airr-strict"
```

Lean declaration names use `::` in AirR. For example, import `Nat.lt_add_right`
with `use airr_math::Nat::lt_add_right`. Import the theorem directly so the
built-in type `Nat` stays in scope. In `lt_add_right(k, inside)`, AirR infers
the two endpoints from `inside: i < n`. Use `lt_add_left(k, inside)` for
the bound `i < k + n`.

To migrate `lt_add_right(i, n, k, inside)`, drop the first two arguments.
The older names `nat::lt_add_right_of_lt` and `nat::lt_add_left_of_lt`
still take all four arguments.

An index in the first `n` entries stays valid if you append `k` entries.
When the new length is an arbitrary `end`, you need a bound relating it to `n`.

`work/bounds.airr`

```rust
use airr_math::Nat::lt_add_right
use airr_math::tactic::{apply_then_trivial, solve_by_elim, trivial}

proof fn append(i: Nat, n: Nat, k: Nat)
    requires inside: i < n
    ensures i < n + k
by { exact(lt_add_right(k, inside)) }

proof fn read(i: Nat, n: Nat, end: Nat)
    requires inside: i < n
    requires fits: n <= end
    ensures i < end && i < n
by {
    apply(And::intro)
    solve_by_elim(Nat::lt_trans, Nat::lt_of_lt_of_le)
    trivial()
}

proof fn pair(P: Prop, n: Nat)
    requires p: P
    ensures P && n == n
by { apply_then_trivial(And::intro) }
```

```sh
airr check --offline --proof-report work/bounds.airr
```

In `read`, the first rule needs `n < end`. The bound permits equality.
`solve_by_elim` restores the goal and tries the second rule, which accepts `n <= end`.
The second goal `i < n` remains for `trivial()`. Remove `fits` to see both
original goals after the search fails.

`trivial()` closes one goal using a local hypothesis or reflexivity.
`apply_then_trivial` runs it on just the subgoals the rule creates.
In `pair`, the two proofs are `p` and reflexivity.

## Combine rewriting and search

`rw(same)` changes the right side of the conjunction into a reflexive
equality. The left side needs both implications.

`work/chain.airr`

```rust
use airr_math::tactic::solve_by_elim

proof fn chain(P: Prop, Q: Prop, R: Prop, x: Nat, y: Nat)
    requires p: P
    requires pq: P -> Q
    requires qr: Q -> R
    requires same: x == y
    ensures R && x + 1 == y + 1
by {
    rw(same)
    solve_by_elim(And::intro, pq, qr)
}
```

```sh
airr check --offline --proof-report work/chain.airr
```

`solve_by_elim` tries local evidence and reflexivity first. It then searches
the listed rules in order, starting with shorter proofs. The search allows
up to four rule applications in a proof and 64 attempts in total. The
checker also enforces its own work limits. When calling the tactic from
another AirR `const fn`, pass the rules as one `Vec<Expr>`.

## Simplify with a list of equalities

In `chain`, the first rule looks for `y`. It only finds one on the second
pass, after `xy` has changed `x` into `y`. Each pass also evaluates constant
expressions. Use `.symm()` to reverse an equality.

`work/simplify.airr`

```rust
use airr_math::tactic::{simp_rw, norm_num}

proof fn chain(x: Nat, y: Nat, z: Nat)
    requires xy: x == y
    requires yz: y == z
    ensures x + 7 == z + (3 + 4)
by { simp_rw(yz, xy) }

proof fn reverse(x: Nat, y: Nat, z: Nat)
    requires xy: x == y
    requires yz: y == z
    ensures x == z
by { simp_rw(xy.symm(), yz.symm()) }

proof fn signed(x: Int)
    requires value: x == -3
    ensures x * 4 + 7 == -5
by { simp_rw(value) }

proof fn power() ensures Nat::pow(2, 8) == 256 by { norm_num() }
proof fn debit() ensures -2 * 4 + 7 == -1 by { norm_num() }
```

```sh
airr check --offline --proof-report work/simplify.airr
```

`simp_rw` can leave a simpler goal for the next step. It restores the
original goal on a cycle or when it reaches 16 passes or 64 rule attempts.
Try `simp_rw(xy, xy.symm())` in `reverse` to see the cycle diagnostic.

Use `norm_num()` when computation alone should close an equality. It handles
natural number addition, multiplication and powers, and integer addition
and multiplication with signed literals. The checker verifies the result.
Changing `-1` to `1` in `debit` makes the tactic fail.

## Combine bounds and expand a square

Suppose two operations cost 3 and 2 units each. Bounds on their counts
give a bound on total cost. A strict improvement in the first count
only guarantees a strict saving if the first operation costs something.

`work/weights.airr`

```rust
use airr_math::Nat::{weighted_sum_le, weighted_sum_lt, add_sq, pow_two}
use airr_math::tactic::apply_then_trivial

proof fn cost(i: Nat, n: Nat, j: Nat, k: Nat)
    requires rows: i <= n
    requires cols: j <= k
    ensures 3 * i + 2 * j <= 3 * n + 2 * k
by { apply_then_trivial(weighted_sum_le(i, n, j, k, 3, 2)) }

proof fn below(i: Nat, n: Nat, j: Nat, k: Nat, m: Nat)
    requires rows: i < n
    requires cols: j <= k
    requires positive: 0 < m
    ensures m * i + 2 * j < m * n + 2 * k
by { apply_then_trivial(weighted_sum_lt(i, n, j, k, m, 2)) }

proof fn area(x: Nat, y: Nat)
    ensures Nat::pow(x + y, 2) == x * x + 2 * (x * y) + y * y
by { rw(add_sq(x, y), pow_two(x), pow_two(y)) }
```

```sh
airr check --offline --proof-report work/weights.airr
```

Remove `positive` in `below` to see the missing goal `0 < m`. When `m`
is zero, the first count contributes nothing. In `area`, cutting the
square into four pieces gives two rectangles of area `x * y`. Delete
`+ 2 * (x * y)` to see the missing area in the remaining goal.

## Choose weights and normalize polynomials

With fixed costs, `linarith()` can choose the weights for you. In `transit`,
three copies of each of the first two bounds give `3 * x + 3 <= 3 * z`.
Two copies of the last bound account for the other operation.

`work/automatic.airr`

```rust
use airr_math::tactic::{linarith, ring}

proof fn transit(x: Nat, y: Nat, z: Nat, u: Nat, v: Nat)
    requires xy: x < y
    requires yz: y <= z
    requires uv: u <= v
    ensures 3 * x + 2 * u < 3 * z + 2 * v
by { linarith() }

proof fn cancel(x: Nat, y: Nat, k: Nat)
    requires h: x + k <= y + k
    ensures x <= y
by { linarith() }

proof fn exchange(x: Nat, y: Nat)
    ensures x * y + x + y == y + x + y * x
by { ring() }

proof fn three(x: Nat, y: Nat, z: Nat)
    ensures Nat::pow(x + y + z, 2) ==
        x * x + y * y + z * z + 2 * (x * y + y * z + z * x)
by { ring() }
```

```sh
airr check --offline --proof-report work/automatic.airr
```

Both tactics work over `Nat` with `airr-strict`. Try weakening `xy` to
`x <= y` or changing the factor `2` in `three` to `3`. Each change leaves a
goal that the checker refuses to close.

- `linarith()` uses local linear `<=` and `<` bounds. It treats `a < b` as
  `a + 1 <= b` and allows unused nonnegative terms on the right. It tries
  up to 256 additions of premise rows, with total weight at most 16 per
  combination. It supports up to 16 natural number variables, 12 linear
  premises and coefficients up to a billion on each side. For a variable
  cost such as `m * i`, use `weighted_sum_lt` with a proof of `0 < m`.
- `ring()` groups like terms in a fixed variable order and verifies both
  sides against the same polynomial. It accepts addition, multiplication,
  `Nat::succ` and `Nat::pow` with literal exponents from 0 to 8. Coefficients
  must fit in `u64`. The normal form has a nesting limit of 24.

## Reuse power and sum laws

Import `pow_add` once. The type of its first argument selects a
[Monoid](../../airr_math/src/Mathlib/Algebra/Group/Monoid.airr).
In `split_power`, the bound `M: Monoid` supplies the operations and laws.
In `client`, `a: Nat` selects [Nat.instMonoid](../../airr_math/src/Mathlib/Algebra/Group/Nat/Defs.airr).

`work/monoid.airr`

```rust
use airr_math::pow_add
use airr_math::Monoid::Monoid

proof fn split_power<M: Monoid>(a: M, m: Nat, n: Nat)
    ensures M::pow(a, m + n) == M::pow(a, m) * M::pow(a, n)
by { exact(pow_add(a, m, n)) }

proof fn client(a: Nat, m: Nat, n: Nat)
    ensures Nat::pow(a, m + n) == Nat::pow(a, m) * Nat::pow(a, n)
by { exact(pow_add(a, m, n)) }
```

```sh
airr check --offline --proof-report work/monoid.airr
```

Use `M::pow(a, n)` for a natural exponent. It makes the same call as
`M::npow(n, a)`. Both come from `NPow`. The bound `M: Monoid` adds the
power laws. In `npow_eq_pow(m + n, a)`, AirR selects the instance
using the base `a`, even though the exponent comes first. The call
`one_pow(n)` uses the only available monoid. With two target types,
write `one_pow(M, n)` to select `M`. In program code, `^` means bitwise XOR.

`work/power-laws.airr`

```rust
use airr_math::Monoid::Monoid
use airr_math::{npow_eq_pow, pow_zero, pow_succ, one_pow}

proof fn client<M: Monoid>(a: M, m: Nat, n: Nat)
    ensures M::npow(m + n, a) == M::pow(a, m + n) &&
        (M::pow(a, 0) == M::pow(1, n) && M::pow(a, n + 1) == M::pow(a, n) * a)
by {
    exact(And::intro(npow_eq_pow(m + n, a),
        And::intro(Eq::trans(pow_zero(a), Eq::symm(one_pow(n))), pow_succ(a, n))))
}
```

```sh
airr check --offline --proof-report work/power-laws.airr
```

To select an instance explicitly, pass its operations and evidence to
`pow_add_of_monoid`. As in Lean, `npow` takes the exponent first, so
`|k| |x| Nat::pow(x, k)` reverses the arguments. If you supply the five
laws by hand, group the two identity laws together as the evidence for
`MulOneClass`. The library's `instMonoid` already does this.

`work/monoid-explicit.airr`

```rust
use airr_math::pow_add_of_monoid
use airr_math::Nat::instMonoid

proof fn client(a: Nat, m: Nat, n: Nat)
    ensures Nat::pow(a, m + n) == Nat::pow(a, m) * Nat::pow(a, n)
by {
    exact(pow_add_of_monoid(Nat, 1, |x| |y| x * y, |k| |x| Nat::pow(x, k),
        instMonoid, a, m, n))
}
```

```sh
airr check --offline --proof-report work/monoid-explicit.airr
```

Change the unit to `0` and check again. The proof of `1 * x == x` cannot
justify `0 * x == x`. Restore `1` before continuing. A local
`instance s: Monoid<Nat>` takes precedence over the module instance.
Two matching locals require an explicit choice.

The same call works for a [Semiring](../../airr_math/src/Mathlib/Algebra/Ring/Defs.airr).
AirR takes the multiplicative operations and the five Monoid laws from
the bound on `R`. You can also use `CommMonoid` or `CommSemiring`.

`work/semiring.airr`

```rust
use airr_math::{Semiring, pow_add}

proof fn client<R: Semiring>(a: R, m: Nat, n: Nat)
    ensures R::pow(a, m + n) == R::pow(a, m) * R::pow(a, n)
by { exact(pow_add(a, m, n)) }
```

```sh
airr check --offline --proof-report work/semiring.airr
```

A direct local `Monoid` has priority. For a local `Semiring` and a separate
`CommMonoid` on the same type, `pow_add` selects the `Semiring`. To choose
the other instance `c`, pass `c::one()`, `c::mul`, `c::npow` and
`c::toMonoid` to `pow_add_of_monoid`.

In a proof with `R: Semiring`, `x * y` and `x + y` call `R::mul(x, y)`
and `R::add(x, y)`. The exponents in `m + n` are still natural numbers.
Multiplication uses the same instance as `pow_add`. If two instances
tie, name the operation explicitly, for example `c::mul(x, y)`.

The numeral in each argument takes its type from the operation. In
`R::pow(x, 0) + 0 == 1`, the exponent is a `Nat`. The second zero and the
one are `R::zero()` and `R::one()`. The argument of `R::add_zero` also
has type `R`.

`work/zero-power.airr`

```rust
use airr_math::Semiring

proof fn client<R: Semiring>(x: R)
    ensures R::pow(x, 0) + 0 == 1
by {
    rw(R::npow_zero(x), R::add_zero(1))
}
```

```sh
airr check --offline --proof-report work/zero-power.airr
```

Use `pow_one` and `pow_two` with the same instance selection as `pow_add`.

`work/small-powers.airr`

```rust
use airr_math::{Semiring, pow_one, pow_two}

proof fn first<R: Semiring>(a: R)
    ensures R::pow(a, 1) == a
by { exact(pow_one(a)) }

proof fn client<R: Semiring>(a: R)
    ensures R::pow(a, 2) == a * a
by { exact(pow_two(a)) }
```

```sh
airr check --offline --proof-report work/small-powers.airr
```

Here `2` is a natural exponent. As a semiring element it stands for
[`R::natCast(2)`](#keep-exponents-natural).

Use `pow_mul(a, m, n)` to turn a product of exponents into two
successive powers. First raise the base to `m`, then raise the result
to `n`. The argument order is the same for generic and natural bases.

`work/nested-powers.airr`

```rust
use airr_math::pow_mul
use airr_math::Monoid::Monoid

proof fn nested<M: Monoid>(a: M, m: Nat, n: Nat)
    ensures M::pow(a, m * n) == M::pow(M::pow(a, m), n)
by { exact(pow_mul(a, m, n)) }

proof fn client(a: Nat, m: Nat, n: Nat)
    ensures Nat::pow(a, m * n) == Nat::pow(Nat::pow(a, m), n)
by { exact(pow_mul(a, m, n)) }
```

```sh
airr check --offline --proof-report work/nested-powers.airr
```

After the first rewrite below, the base for `pow_two` is the result
of `R::pow(x, m)`. AirR uses its return type to find the monoid.

`work/square-power.airr`

```rust
use airr_math::{Semiring, pow_mul, pow_two}

proof fn client<R: Semiring>(x: R, m: Nat)
    ensures R::pow(x, m * 2) == R::pow(x, m) * R::pow(x, m)
by {
    rw(pow_mul(x, m, 2), pow_two(R::pow(x, m)))
}
```

```sh
airr check --offline --proof-report work/square-power.airr
```

For a natural base you can also import `airr_math::Nat::pow_mul` to
use the [direct induction proof](../../airr_math/src/Init/Data/Nat/Lemmas.airr).

Use both distributive laws to expand a product. Keep the factors in order
because a semiring need not have commutative multiplication.

`work/expand-product.airr`

```rust
use airr_math::Semiring

proof fn client<R: Semiring>(a: R, b: R, c: R, d: R)
    ensures (a + b) * (c + d) == (a * c + a * d) + (b * c + b * d)
by {
    rw(R::right_distrib(a, b, c + d),
        R::left_distrib(a, c, d), R::left_distrib(b, c, d))
}
```

```sh
airr check --offline --proof-report work/expand-product.airr
```

The original explicit forms of `airr_math::pow_add` and `pow_mul` take a type,
a unit, multiplication and powers, followed by the values and the laws they need.
For example, `pow_mul` uses associativity and a right unit. To split a
power of a product, `Commute::mul_pow` also needs a left unit and a
proof that the two factors commute.

Pass a binary operation as two nested closures, such as `|a| |b| a * b`.
Pass a universally quantified law by name. For example, `Nat::mul_one`
supplies `x * 1 == x` for every `x` that the proof uses.

`work/algebra.airr`

```rust
use airr_math::Monoid::pow_mul
use airr_math::Commute::mul_pow
use airr_math::Nat::mul_assoc
use airr_math::Finset::mul_sum

proof fn power_of_power(x: Nat, m: Nat, n: Nat)
    ensures Nat::pow(x, m * n) == Nat::pow(Nat::pow(x, m), n)
by {
    exact(pow_mul(Nat, 1, |a| |b| a * b, |a| |k| Nat::pow(a, k),
        x, m, Nat::mul_one, mul_assoc, Nat::pow_zero, Nat::pow_succ, n))
}

proof fn product_power(x: Nat, y: Nat, n: Nat)
    ensures Nat::pow(x * y, n) == Nat::pow(x, n) * Nat::pow(y, n)
by {
    exact(mul_pow(Nat, 1, |a| |b| a * b, |a| |k| Nat::pow(a, k),
        x, y, Nat::one_mul, Nat::mul_one, mul_assoc, Nat::pow_zero, Nat::pow_succ,
        Nat::mul_comm(x, y), n))
}

proof fn cost(sum: fn(fn(Nat) -> Nat, Nat) -> Nat, price: Nat, units: fn(Nat) -> Nat)
    requires empty: forall |g: fn(Nat) -> Nat| sum(g, 0) == 0
    requires push: forall |g: fn(Nat) -> Nat, k: Nat| sum(g, Nat::succ(k)) == sum(g, k) + g(k)
    ensures forall |n: Nat| sum(|i| price * units(i), n) == price * sum(units, n)
by {
    intro(n)
    exact(mul_sum(Nat, 0, |a| |b| a + b, |a| |b| a * b,
        sum, price, units, empty, push, Nat::mul_zero(price), Nat::mul_add(price), n))
}
```

```sh
airr check --offline --proof-report work/algebra.airr
```

In `cost`, `sum(g, n)` covers indices from 0 up to but excluding `n`.
At a fixed price you can add up the units before multiplying. Change
`units(i)` to `units(Nat::succ(i))` on the left to see the off-by-one error.

The [sum proofs](../../airr_math/src/Mathlib/Algebra/BigOperators/Group/Finset/Defs.airr) use `map_sum`
for any map that preserves zero and addition. Multiplying on the left
gives `mul_sum`. Multiplying on the right gives `sum_mul`.
Neither step needs commutative multiplication.
For a fixed charge `c` per item, `Finset::sum_const` gives `c * of_nat(n)`.
Both the constant and mapped sum proofs use `sum_range_unique`. Two
prefixes agree if they start at zero and add the same term at each step.

## Split a range sum

Use `Finset::sum_range_add(f, n, m)` to split a sum after `n` terms.
The second part has length `m` and starts at `f(n)`. For example, splitting
five terms after two gives `f(0) + f(1)` and `f(2) + f(3) + f(4)`.

`work/split-range.airr`

```rust
use airr_math::AddCommMonoid
use airr_math::Finset::sum_range_add

proof fn client<M: AddCommMonoid>(
    f: fn(Nat) -> M, n: Nat, m: Nat, sum: fn(fn(Nat) -> M, Nat) -> M
)
    requires empty: forall |g: fn(Nat) -> M| sum(g, 0) == 0
    requires push: forall |g: fn(Nat) -> M, k: Nat| sum(g, Nat::succ(k)) == sum(g, k) + g(k)
    ensures sum(f, n + m) == sum(f, n) + sum(|i| f(n + i), m)
by { exact(sum_range_add(f, n, m, sum, empty, push)) }
```

```sh
airr check --offline --proof-report work/split-range.airr
```

The first three arguments match Lean's `Finset.sum_range_add f n m`.
AirR represents a prefix by the operation `sum` and the proofs `empty` and
`push`. Passing these three arguments specializes the result to that
operation. You can also write `sum_range_add(f, n, m)(sum, empty, push)`.
The result type of `f` selects the `AddCommMonoid` instance.
For `f: fn(Nat) -> Nat`, the library supplies `Nat::instAddCommMonoid`.

The [explicit form](../../airr_math/src/Mathlib/Algebra/BigOperators/Group/Finset/Basic.airr)
also works for noncommutative addition. It takes
`zero`, `add`, a right identity law and associativity along with the prefix
operation and its equations.

## Distribute a factor over a range sum

Use `mul_sum` to move a left factor inside the sum and `sum_mul` to move
a right factor inside. Here the length `n` represents Lean's
`Finset.range n`. The two calls keep each factor on its original side.
Neither a multiplicative identity nor associativity of multiplication is
required.

`work/range-factors.airr`

```rust
use airr_math::NonUnitalNonAssocSemiring
use airr_math::Finset::{mul_sum, sum_mul}

proof fn client<R: NonUnitalNonAssocSemiring>(
    n: Nat, f: fn(Nat) -> R, a: R, sum: fn(fn(Nat) -> R, Nat) -> R
)
    requires empty: forall |g: fn(Nat) -> R| sum(g, 0) == 0
    requires push: forall |g: fn(Nat) -> R, k: Nat| sum(g, Nat::succ(k)) == sum(g, k) + g(k)
    ensures a * sum(f, n) == sum(|i| a * f(i), n) &&
        sum(f, n) * a == sum(|i| f(i) * a, n)
by {
    exact(And::intro(mul_sum(n, f, a, sum, empty, push),
        sum_mul(n, f, a, sum, empty, push)))
}
```

```sh
airr check --offline --proof-report work/range-factors.airr
```

With a natural-valued function, AirR selects
[`Nat::instNonUnitalNonAssocSemiring`](../../airr_math/src/Mathlib/Algebra/Ring/Nat.airr).
To take a left factor back out, use
`Eq::symm(mul_sum(n, f, a, sum, empty, push))`.
The earlier explicit call in `cost` still takes the factor out.

## Cast natural numbers into another type

Use `R::natCast(n)` to turn a natural number into an element of `R`.
The [addition lemmas](../../airr_math/src/Mathlib/Data/Nat/Cast/Defs.airr)
need only `AddMonoidWithOne`. Addition can be noncommutative, and
`R` need not have multiplication.

`work/cast-add.airr`

```rust
use airr_math::AddMonoidWithOne
use airr_math::Nat::{cast_add, cast_one}

proof fn client<R: AddMonoidWithOne>(m: Nat, n: Nat)
    ensures R::natCast(m + n + 1) == R::natCast(m) + R::natCast(n) + 1
by {
    rw(cast_add(m + n, 1), cast_add(m, n), cast_one())
}
```

```sh
airr check --offline --proof-report work/cast-add.airr
```

To move a product through the cast, use
[`cast_mul`](../../airr_math/src/Mathlib/Data/Nat/Cast/Basic.airr).
`NonAssocSemiring` supplies distributivity and the laws for zero and
one. The proof works even when multiplication is nonassociative.

`work/cast-product.airr`

```rust
use airr_math::NonAssocSemiring
use airr_math::Nat::{cast_add_one, cast_one_add, cast_mul}

proof fn client<R: NonAssocSemiring>(m: Nat, n: Nat)
    ensures R::natCast((m + 1) * (1 + n)) == (R::natCast(m) + 1) * (1 + R::natCast(n))
by {
    rw(cast_mul(m + 1, 1 + n), cast_add_one(m), cast_one_add(n))
}
```

```sh
airr check --offline --proof-report work/cast-product.airr
```

Here `m` and `n` are natural numbers, so neither identifies the target
type. AirR infers it when only one local type provides the required
operations and laws. When two types qualify, put the type first.
This works for calls with no value arguments too.

`work/cast-target.airr`

```rust
use airr_math::{Semiring, AddMonoidWithOne}
use airr_math::Nat::{cast_one, cast_add}

proof fn client<R: Semiring, S: AddMonoidWithOne>(m: Nat, n: Nat)
    ensures R::natCast(m + n) == R::natCast(m) + R::natCast(n) && S::natCast(1) == 1
by { exact(And::intro(cast_add(R, m, n), cast_one(S))) }
```

```sh
airr check --offline --proof-report work/cast-target.airr
```

### Keep exponents natural

Numerals from `2` upwards use `natCast` when the expected type is a
generic type. In `R::pow(2, 2)`, the first `2` means `R::natCast(2)`
and the second is a natural exponent. Without a target type, a numeral
defaults to `Nat`. The constants `0` and `1` use `zero` and `one` separately.

The following equalities need only [`NatCast`](../../airr_math/src/Init/Data/Cast.airr).
There are no arithmetic laws to prove for this instance.

`work/cast-numerals.airr`

```rust
use airr_math::NatCast
use airr_math::Nat::{cast_two, cast_three, cast_four}

proof fn client<R: NatCast>()
    ensures R::natCast(2) == 2 && (R::natCast(3) == 3 && R::natCast(4) == 4)
by { exact(And::intro(cast_two(), And::intro(cast_three(), cast_four()))) }
```

```sh
airr check --offline --proof-report work/cast-numerals.airr
```

To square `2` in a semiring, unfold the power twice. The second
argument of `npow_succ` is the base, even at exponent zero.

`work/square-two.airr`

```rust
use airr_math::Semiring

proof fn client<R: Semiring>()
    ensures R::pow(2, 2) == R::natCast(2) * 2
by {
    rw(R::npow_succ(1, 2), R::npow_succ(0, 2), R::npow_zero(2), R::one_mul(2))
}
```

```sh
airr check --offline --proof-report work/square-two.airr
```

## Advance the index by two

Suppose a sequence repeats every two entries. A bound on its first
two entries covers the whole sequence. Each step preserves the bound
for one parity, starting at index 0 for even indices and 1 for odd ones.

`work/alternating.airr`

```rust
use airr_math::Nat::twoStepInduction

proof fn alternating(f: fn(Nat) -> Nat, bound: Nat)
    requires first: f(0) <= bound
    requires second: f(Nat::succ(0)) <= bound
    requires period: forall |k: Nat| f(Nat::succ(Nat::succ(k))) == f(k)
    ensures forall |n: Nat| f(n) <= bound
by {
    apply(twoStepInduction, |i| f(i) <= bound, first, second)
    intro(k)
    intro(ih)
    intro(next_bound)
    rw(period(k))
    exact(ih)
}
```

```sh
airr check --offline --proof-report work/alternating.airr
```

`twoStepInduction` supplies bounds at both `k` and `k + 1`. Periodicity
lets this proof use just the first one, `ih`.

Remove `, second` from the `apply` call. The first open goal becomes
`f(Nat::succ(0)) <= bound`. Only the second initial bound covers it.

## Compute exact fractions

[Rat](../../airr_math/src/Init/Data/Rat/Basic.airr) stores two arbitrary-precision integers.
Use `Rat::ratio(n, d)` for `i64` inputs and `Rat::normalize(n, d)` for `BigInt`
inputs. Omitting the second argument of `ratio` makes an integer.
`Rat::ofInt(n)` embeds a `BigInt` with denominator one. The accessors
`num()` and `den()` return copies so the fraction stays in lowest terms.

`work/fractions.airr`

```rust
use airr_math::Rat
use std::cmp::Ordering

third := Rat::ratio(1, 3)
sixth := Rat::ratio(1, 6)
half := third.add(sixth)
assert_eq(half, Rat::ratio(1, 2))
assert_eq(half.sub(third), sixth)
assert_eq(half.mul(third), sixth)
assert_eq(half.div(sixth), Rat::ratio(3))
assert_eq(half.cmp(sixth), Ordering::Greater)
print(half.num())
print(half.den())
```

```sh
airr run --offline work/fractions.airr
```

The program prints `1` and `2`. The sum starts as 9/18. The constructor
divides both entries by their greatest common divisor, keeps the denominator
positive and stores zero as 0/1. A zero denominator or division by a zero
fraction raises `DivisionByZeroError`. No floating-point conversion is involved.

## Lift a natural power to integers

When the base comes from a natural number, prove the identity in `Nat`
and move the result through `Int::ofNat`. This works in the strict project.
The [cast lemmas](../../airr_math/src/Init/Data/Int/Lemmas.airr) and
[`natCast_pow`](../../airr_math/src/Init/Data/Int/Pow.airr) use definitional
equality. The report for `lifted` lists no axioms.

`work/lifted.airr`

```rust
use airr_math::Int::{natCast_mul, natCast_pow}
use airr_math::Nat::pow_add

proof fn lifted(a: Nat, m: Nat, n: Nat)
    ensures Int::pow(Int::ofNat(a), m + n)
        == Int::pow(Int::ofNat(a), m) * Int::pow(Int::ofNat(a), n)
by {
    rw(natCast_pow(a, m + n).symm(), pow_add(a, m, n),
        natCast_mul(Nat::pow(a, m), Nat::pow(a, n)),
        natCast_pow(a, m), natCast_pow(a, n))
}
```

```sh
airr check --offline --proof-report work/lifted.airr
```

## Expand a square over integers

The [integer multiplication proofs](../proofs/07-divisibility.md) need no axioms.
The extension also contains classical results such as `Classical::choose_spec`.
AirR checks the imported package under the root project's policy, so use a
separate project with `lean-compatible` for the extension. Both projects
work offline without installing Lean.

`work/int/AirR.toml`

```toml
[package]
name = "squares"
version = "0.1.0"

[dependencies]
airr_math = { path = "../../airr_math" }
airr_math_with_lean = { path = "../../airr_math_with_lean" }

[proof]
axioms = "lean-compatible"
```

`work/int/square.airr`

```rust
use airr_math_with_lean::Int::{add_mul, add_sq}

proof fn distribute(x: Int, y: Int, z: Int)
    ensures (x + y) * z == x * z + y * z
by { exact(add_mul(x, y, z)) }

proof fn square(x: Int, y: Int)
    ensures (x + y) * (x + y) == (x * x + x * y) + (x * y + y * y)
by { exact(add_sq(x, y)) }
```

```sh
airr check --offline --proof-report work/int/square.airr
```

The report for `square` lists `"used":[]`. The two copies of
`x * y` are the cross terms, even if a side is negative.

The same sum law works for a debit of two units per item. The empty
sum costs zero by computation. Distributing the charge uses
`Int::mul_add`. Both cost proofs pass the strict check.

`work/int/fees.airr`

```rust
use airr_math::Finset::mul_sum

proof fn empty_cost() ensures -2 * 0 == 0 by { simp_only() }

proof fn signed_cost(sum: fn(fn(Nat) -> Int, Nat) -> Int, units: fn(Nat) -> Int)
    requires empty: forall |g: fn(Nat) -> Int| sum(g, 0) == 0
    requires push: forall |g: fn(Nat) -> Int, k: Nat| sum(g, Nat::succ(k)) == sum(g, k) + g(k)
    ensures forall |n: Nat| sum(|i| -2 * units(i), n) == -2 * sum(units, n)
by {
    intro(n)
    exact(mul_sum(Int, 0, |a| |b| a + b, |a| |b| a * b,
        sum, -2, units, empty, push, empty_cost(), Int::mul_add(-2), n))
}
```

```sh
airr check --offline --proof-report work/int/fees.airr
```

## Split a power of an arbitrary integer

Use the [integer project](#expand-a-square-over-integers) and import
[`instMonoid`](../../airr_math_with_lean/src/Mathlib/Algebra/Group/Int/Defs.airr)
in the caller. The same `pow_add` now accepts negative bases too. Both
exponents still have type `Nat`.

`work/int/monoid.airr`

```rust
use airr_math::pow_add
use airr_math_with_lean::Int::instMonoid

proof fn client(a: Int, m: Nat, n: Nat)
    ensures Int::pow(a, m + n) == Int::pow(a, m) * Int::pow(a, n)
by { exact(pow_add(a, m, n)) }
```

```sh
airr check --offline --proof-report work/int/monoid.airr
```

Importing the instance under an alias also works. A local
`instance s: Monoid<Int>` takes priority. The integer instance and its
multiplication and power lemmas use no axioms.
For the [direct induction proof](../../airr_math_with_lean/src/Init/Data/Int/Pow.airr),
replace both imports with `use airr_math_with_lean::Int::pow_add`.

## Prove the fraction sum

Use the [integer project](#expand-a-square-over-integers) for
[fraction proofs](../../airr_math_with_lean/src/Init/Data/Rat/Lemmas.airr). They reason about
integer numerators and denominators. For nonzero denominators, `n/d = a/b`
exactly when `n*b == a*d`. Here `reduce` checks that the numerator and
denominator both have the factor 9.

`work/int/half.airr`

```rust
use airr_math_with_lean::Init::Data::Rat::Lemmas::reduce

proof fn sum_num() ensures Int::ofNat(1) * 6 + 3 * 1 == 1 * 9 by { simp_only() }
proof fn sum_den() ensures Int::ofNat(3) * 6 == 2 * 9 by { simp_only() }

proof fn third_add_sixth()
    ensures (Int::ofNat(1) * 6 + 3 * 1) * 2 == 1 * (3 * 6)
by {
    exact(reduce(1 * 6 + 3 * 1, 3 * 6, 1, 2, 9, sum_num(), sum_den()))
}
```

```sh
airr check --offline --proof-report work/int/half.airr
```

Try changing the factor passed to `reduce` from 9 to 3. The first
equality no longer applies. To prove that the result is in lowest terms,
`lowest_terms` also asks for a positive factor at least as large as every
common divisor. These proofs work on `Int` pairs. A separate Lean test
translates the `BigInt` operations in `Rat::normalize` and `common_factor`.
For a nonzero input denominator it proves that the remainder decreases,
the final denominator is positive and the reduced pair has the same value.

For comparisons, `le_congr` requires
positive denominators. For division by `p/q`, use `den_ne_zero` to check
the new denominator `b*p` before using the cross-product identity.

## Bound a power with a negative base

Bernoulli's inequality gives `1 + n*x <= (1+x)ⁿ` for `-2 <= x`.
Use the [integer project](#expand-a-square-over-integers) above. At the
endpoint `x = -2`, the base is −1. Its powers alternate between 1 and −1.

`work/int/bound.airr`

```rust
use airr_math_with_lean::Int::one_add_mul_le_pow

proof fn boundary(n: Nat)
    ensures 1 + Int::ofNat(n) * (-2) <= Int::pow(1 + (-2), n)
by { exact(one_add_mul_le_pow(-2, Int::le_refl(-2), n)) }

proof fn lower_bound(x: Int, n: Nat)
    requires above: -2 < x
    ensures 1 + Int::ofNat(n) * x <= Int::pow(1 + x, n)
by { exact(one_add_mul_le_pow(x, Int::le_of_lt(above), n)) }
```

```sh
airr check --offline --proof-report work/int/bound.airr
```

The [generic proof](../../airr_math/src/Mathlib/Algebra/Order/Ring/Pow.airr) uses
[two-step induction](#advance-the-index-by-two) to multiply the induction
hypothesis by a square. The report lists no axioms for either the generic
proof or its integer specialization. Dropping the bound entirely would fail at `x = -4`, `n = 3`,
where the claim becomes −11 ≤ −27.

## Chain two inclusions

The [set operations](../proofs/04-sets.md) give a short route from the
intersection to the union. Choose the intermediate set A. The two goals are
`A ∩ B ⊆ A` and `A ⊆ A ∪ B`. Applying any function to both sets preserves
the inclusion, even when two inputs can have the same output.

`work/sets.airr`

```rust
use airr_math::Set::{Subset, inter_subset_left, subset_union_left, image_mono}

proof fn shared<U: Type>(A: Set<U>, B: Set<U>)
    ensures subset(inter(A, B), union(A, B))
by {
    apply(Subset::trans, U, inter(A, B), A, union(A, B))
    exact(inter_subset_left(U, A, B))
    exact(subset_union_left(U, A, B))
}

proof fn map_shared<U: Type, V: Type>(f: fn(U) -> V, A: Set<U>, B: Set<U>)
    ensures subset(image(f, inter(A, B)), image(f, union(A, B)))
by {
    exact(image_mono(U, V, f, inter(A, B), union(A, B), shared(U, A, B)))
}
```

```sh
airr check --offline --proof-report work/sets.airr
```

Reverse the first inclusion in `shared`. An element on only one list
belongs to the union and fails the intersection test. Restore the original goal.

## Carry a window bound with the index

With a `Nat` bound `n`, `Subtype<initial(n)>` pairs a natural
number `i.val` with a proof `i.property` that `i.val < n`. For `n == 0`
there are no such values.
For a predicate `P` that uses only the value, `lookup` and `read` use the
initial segment. If the predicate also takes the bound as evidence,
use `Fin(n)`. Both types accept expressions such as `n + 1` or `2 * (n + 1)`
as bounds. Construct an index with `Fin::mk(k, hk)` given `hk: k < n`.
The fields are `i.val` and `i.isLt`. The lemma `i.is_lt` supplies the proof
that `i.val < n`. In `p(i.val, i.is_lt)`, the proof must refer to that index.
AirR infers both `n` and `p` in the calls below.

`work/indices.airr`

```rust
use airr_math::Nat::{window_index_of_remaining, lt_remaining_iff, div_lt_self}
use airr_math::Set::{forall_lt_iff_initial, exists_lt_iff_initial}
use airr_math::Nat::{forall_lt_iff_fin, exists_lt_iff_fin}

proof fn translate(n: Nat, start: Nat, rest: Nat, count: Nat, i: Subtype<initial(count)>)
    requires split: n == start + rest
    requires fits: count <= rest
    ensures start + i.val < n
by {
    exact(window_index_of_remaining(start, rest, count, i.val, n, split, fits, i.property))
}

proof fn lookup(n: Nat, P: fn(Nat) -> Prop)
    requires hit: exists |k: Nat| k < n && P(k)
    ensures exists |i: Subtype<initial(n)>| P(i.val)
by {
    exact(Iff::mp(exists_lt_iff_initial(n, P), hit))
}

proof fn read(n: Nat, P: fn(Nat) -> Prop, k: Nat)
    requires all: forall |i: Subtype<initial(n)>| P(i.val)
    requires inside: k < n
    ensures P(k)
by {
    each: forall |j: Nat| j < n -> P(j) := Iff::mpr(forall_lt_iff_initial(n, P), all)
    exact(each(k, inside))
}

proof fn pack_index(n: Nat, p: fn(k: Nat, hk: k < n) -> Prop)
    requires hit: exists |k: Nat, hk: k < n| p(k, hk)
    ensures exists |i: Fin(n)| p(i.val, i.is_lt)
by { exact(Iff::mp(exists_lt_iff_fin, hit)) }

proof fn read_index(n: Nat, p: fn(k: Nat, hk: k < n) -> Prop, j: Nat)
    requires all: forall |i: Fin(n)| p(i.val, i.is_lt)
    requires bound: j < n
    ensures p(j, bound)
by {
    each: forall |k: Nat, hk: k < n| p(k, hk) := Iff::mpr(forall_lt_iff_fin, all)
    exact(each(j, bound))
}

proof fn pivot(lo: Nat, hi: Nat, len: Nat, d: Nat, q: Nat, r: Nat)
    requires size: hi == lo + len
    requires nonempty: 0 < len
    requires divisor: 1 < d
    requires split: len == d * q + r
    ensures lo + q < hi
by {
    smaller: q < len := div_lt_self(len, d, q, r, nonempty, divisor, split)
    exact(Iff::mp(lt_remaining_iff(lo, len, q, hi, size), smaller))
}
```

```sh
airr check --offline --proof-report work/indices.airr
```

In `translate`, `rest` is the length after skipping `start` elements.
`exists_remaining(start, n, bound)` supplies this split given `bound: start <= n`.
In `pivot`, take `d = 2` for a binary search. A positive length gives
`q < len`, so the pivot stays below the exclusive upper bound.

The [window contracts](../by-example/05-contracts.md#how-much-of-the-slice-is-left)
use `usize` subtraction and check that it cannot underflow. In executable
code, [binary search](../by-example/09-search.md) uses `Fin(n)`
for a match and `Fin(n + 1)` for an insertion point. An insertion at `n`
is valid even though the slice has no element at `n`.

## Bound an insertion position

For a slice of length `n`, `Fin::is_le` proves that an insertion position
is at most `n`. If a larger slice has length `m` with `n + 1 <= m`,
`Fin::val_lt_of_le` proves that the same position indexes an element in it.
The last position exists even for an empty slice.

`work/insertion.airr`

```rust
use airr_math::Fin::{is_le, val_lt_of_le}

proof fn insertion(n: Nat, i: Fin(n + 1), m: Nat)
    requires h: n + 1 <= m
    ensures i.val <= n && i.val < m
by { exact(And::intro(i.is_le(), i.val_lt_of_le(h))) }

proof fn end_position(n: Nat)
    ensures exists |i: Fin(n + 1)| i.val == n
by {
    h: n < n + 1 := Nat::lt_of_succ_le(Nat::le_refl(n + 1))
    exact(Exists::intro(Fin::mk(n, h), Eq::refl(n)))
}
```

```sh
airr check --offline --proof-report work/insertion.airr
```

Try changing the first conclusion to `i.val < n`. The proof fails because
`end_position` gives a witness with value `n`.

## Divide natural numbers

For `Nat`, `/` gives the quotient and `%` gives the remainder. Both work in
strict proofs. At zero the quotient is zero and the remainder is the input.
For example, `17 % 0 == 17` holds even though `17 < 0` is false. This explains
the nonzero premise of `mod_eq_iff_lt`.

`work/remainders.airr`

```rust
proof fn examples()
    ensures (17 / 5 == 3 && 17 % 5 == 2) && (17 / 0 == 0 && 17 % 0 == 17)
by {
    apply(And::intro)
    apply(And::intro)
    simp_only()
    simp_only()
    apply(And::intro)
    simp_only()
    simp_only()
}

proof fn in_range(a: Nat, b: Nat)
    requires pos: 0 < b
    ensures a % b < b
by { exact(Nat::mod_lt(a, pos)) }

proof fn gcd_step(a: Nat, b: Nat)
    requires nz: !(b == 0)
    ensures a % b < b
by { exact(Nat::mod_lt(a, Nat::pos_of_ne_zero(nz))) }
```

Use the [extension project](#expand-a-square-over-integers) for the next
three theorems. They use `Nat::div_add_mod` to connect `a / b` and `a % b`
to a split of `a`. All three proofs use no axioms. AirR infers the numbers
from the goal and the premises.

`work/int/division.airr`

```rust
use airr_math_with_lean::Nat::{div_lt_self, div_mod_unique, mod_eq_iff_lt}

proof fn shrink(n: Nat, k: Nat)
    requires pos: 0 < n
    requires step: 1 < k
    ensures n / k < n
by { exact(div_lt_self(pos, step)) }

proof fn identify(a: Nat, b: Nat, d: Nat, c: Nat)
    requires pos: 0 < b
    ensures (a / b == d && a % b == c) <-> (c + b * d == a && c < b)
by { exact(div_mod_unique(pos)) }

proof fn fits(m: Nat, n: Nat)
    requires nonzero: !(n == 0)
    ensures m % n == m <-> m < n
by { exact(mod_eq_iff_lt(nonzero)) }
```

```sh
airr check --offline --proof-report work/remainders.airr
airr check --offline --proof-report work/int/division.airr
```

The bound `c < b` makes the answer unique. With divisor 5, both `5 * 3 + 0`
and `5 * 2 + 5` give 15, but only 0 is a valid remainder. If you already
have a split and the bound, the strict package provides the same theorem
names with explicit quotient and remainder arguments.

## Compute a greatest common divisor

Import `gcd` to use the same argument order as Lean's `Nat.gcd`.
Both the function and `gcd_zero_left` work in the strict package.

`work/gcd.airr`

```rust
use airr_math::Nat::{gcd, gcd_zero_left}
use std::proof::rfl

const assert gcd(0, 0) == 0
const assert gcd(17, 0) == 17
const assert gcd(48, 18) == 6

proof fn boundary(n: Nat)
    ensures gcd(0, n) == n
{ gcd_zero_left(n) }

proof fn sample()
    ensures gcd(48, 18) == 6
by { rfl() }
```

The [definition](../../airr_math/src/Init/Data/Nat/Gcd.airr) uses `decreases m`.
If `m == 0`, it returns `n`. Otherwise the call `gcd(n % m, m)` has a smaller
first argument because `0 < m`. AirR uses the same bound as `gcd_step` above
and checks it when the function is declared. A call such as `gcd(m, m)`
fails that check even if no one calls the function.

For a function with two `Nat` inputs and a `Nat` result, either input can be
the measure. Test it against zero and put the recursive call last in the
nonzero branch. AirR currently accepts zero or a remainder modulo the
measured parameter as its next value.

## Find the block containing an index

With width 4, index 11 is in block 2, at offset 3. Index 12 starts block 3.
`exists_div_mod` supplies the block q and the offset r together with
`i == width * q + r` and `r < width`. Use them to bound the index.

`work/block.airr`

```rust
use airr_math::Nat::{exists_div_mod, div_mod_bounds, div_mod_unique, block_index}

proof fn locate(i: Nat, width: Nat)
    requires pos: 0 < width
    ensures exists |q: Nat| width * q <= i && i < width * Nat::succ(q)
by {
    apply(Exists::elim, exists_div_mod(i, width, pos))
    intro(q)
    intro(rest)
    apply(Exists::elim, rest)
    intro(r)
    intro(pair)
    apply(Exists::intro, q)
    exact(And::right(div_mod_bounds(i, width, q, r, pos, And::right(pair), And::left(pair))))
}

proof fn same_slot(width: Nat, q: Nat, r: Nat, p: Nat, s: Nat)
    requires left: r < width
    requires right: s < width
    requires same: width * q + r == width * p + s
    ensures q == p && r == s
by {
    exact(div_mod_unique(width, q, r, p, s, left, right, same))
}

proof fn read_lane(q: Nat, r: Nat, width: Nat, n: Nat)
    requires lane: r < width
    requires fits: width * Nat::succ(q) <= n
    ensures width * q + r < n
by {
    exact(block_index(q, r, width, n, lane, fits))
}
```

```sh
airr check --offline --proof-report work/block.airr
```

`locate` needs a positive width. `same_slot` needs both lanes to be inside
their blocks. Otherwise lane `width` aliases lane zero of the next block.
For machine integers, see [pages and block starts](../by-example/05-contracts.md#how-many-pages-fit).
To use `read_lane`, the entire block must fit
in the slice. Changing `r < width` to `r <= width` would allow the first
position past the block. The checker rejects that change.

For congruences, `mod_eq_add` and `mod_eq_mul` use witnesses of the form
`a + d * p == b + d * q`. For example, `13 + 4 * 0 == 1 + 4 * 3` shows that
13 and 1 occupy the same lane. The lemmas combine two such equalities for
the same width `d`. Both witnesses stay in the natural numbers.

## Combine congruences

Mathlib defines `Nat.ModEq n a b` by equality of the two remainders.
In the extension, write that equality directly. `ModEq::add` and
`ModEq::mul` infer the common modulus and all four operands. At modulus
zero, the premise reduces to equality of the inputs.

`work/int/congruences.airr`

```rust
use airr_math_with_lean::Nat::{ModEq, modEq_zero_iff}

proof fn combine(n: Nat, a: Nat, b: Nat, c: Nat, d: Nat)
    requires left: a % n == b % n
    requires right: c % n == d % n
    ensures (a + c) % n == (b + d) % n && (a * c) % n == (b * d) % n
by {
    exact(And::intro(ModEq::add(left, right), ModEq::mul(left, right)))
}

proof fn at_zero(a: Nat, b: Nat)
    ensures a % 0 == b % 0 <-> a == b
by { exact(modEq_zero_iff()) }
```

```sh
airr check --offline --proof-report work/int/congruences.airr
```

## When does narrowing preserve a value?

Split 257 into `256 * 1 + 1`. Keeping only the low byte gives 1.
For any natural number `x`, the low byte equals `x` exactly when `x < 256`.
For a product the same strict bound lets us drop the remainder operation.

`work/casts.airr`

```rust
use airr_math::Nat::{mod_eq_iff_lt, div_mod_of_lt, add_mod_of_carry, narrow_twice}

proof fn byte_fits(x: Nat, hi: Nat, lo: Nat)
    requires split: x == 256 * hi + lo
    requires inside: lo < 256
    ensures lo == x <-> x < 256
by {
    exact(mod_eq_iff_lt(x, 256, hi, lo, inside, split))
}

proof fn product_fits(x: Nat, y: Nat, d: Nat, q: Nat, r: Nat)
    requires fits: x * y < d
    requires split: x * y == d * q + r
    requires inside: r < d
    ensures r == x * y
by {
    exact(And::right(div_mod_of_lt(x * y, d, q, r, fits, inside, split)))
}

proof fn add_bytes(x: Nat, y: Nat, q: Nat, r: Nat)
    requires left: x < 256
    requires right: y < 256
    requires carry: 256 <= x + y
    requires split: x + y == 256 * q + r
    requires inside: r < 256
    ensures q == 1 && x + y == 256 + r
by {
    exact(add_mod_of_carry(x, y, 256, q, r, left, right, carry, inside, split))
}

proof fn low_byte_twice(x: Nat, hi: Nat, mid: Nat, q: Nat, lo: Nat)
    requires first: x == (256 * 256) * hi + mid
    requires second: mid == 256 * q + lo
    requires inside: lo < 256
    ensures x == 256 * (256 * hi + q) + lo && lo < 256
by {
    exact(narrow_twice(x, 256, 256 * 256, 256, hi, mid, q, lo,
                       Eq::refl(256 * 256), first, second, inside))
}
```

```sh
airr check --offline --proof-report work/casts.airr
```

Two bytes sum to at most 510, so a carry subtracts exactly one block of
256. A product can span many blocks. The last proof shows why keeping
16 bits and then eight gives the same low byte as keeping eight directly.
The [machine integer example](../by-example/05-contracts.md#what-happens-at-255)
checks the actual cast and three overflow policies.

## Which duplicate did the search find?

Two successful searches agree if both exclude every earlier match. A match
alone does not identify a unique position. Take `P(k)` to mean that index `k`
is in bounds and its key equals the target.

`work/sequence.airr`

```rust
use airr_math::Nat::first_match_unique

proof fn same_hit(P: fn(Nat) -> Prop, i: Nat, j: Nat)
    requires found: P(i)
    requires again: P(j)
    requires left: forall |k: Nat| k < i -> !P(k)
    requires right: forall |k: Nat| k < j -> !P(k)
    ensures i == j
by { exact(first_match_unique(P,i,j,found,again,left,right)) }
```

Use `List::IsPrefix::trans` for prefixes and `Monotone::comp` for two
order-preserving maps.

## Compose two extracts

Lean's `Array.extract` clips the stop to the length of the array.
Taking `[i, j)` and then `[k, l)` gives the same array as taking
`[i + k, min(i + l, j))` once. For example, on `[10, 20, 30, 40, 50]`,
taking `[1, 4)` and then `[1, 9)` gives `[30, 40]`. Dropping the minimum
would incorrectly include `50`.

[`Array::extract_extract`](../../airr_math/src/Init/Data/Array/Extract.airr)
proves the formula for any array representation with a read operation
that returns a distinguished value outside the array. Supply the operations,
the two rules for reading an extract, equality by reads and the rule
`a < min(b, c) <-> a < b && a < c`. The start and stop indices are inferred.

An AirR slice requires both ends to be in bounds and in order.
Use `extract_extract_bounds` to check two slices without subtracting
the outer start. An empty slice at the end is valid.

`work/extract.airr`

```rust
use airr_math::Array::extract_extract_bounds

# The outer slice ends at j. The inner slice ends at l relative to i.
proof fn checked_end(i: Nat, j: Nat, k: Nat, l: Nat, size: Nat)
    requires outer: j <= size
    requires ordered: k <= l
    requires fits: i + l <= j
    ensures exists |m: Nat| j == i + m && (j <= size && (k <= l && l <= m))
by {
    apply(Iff::mpr, extract_extract_bounds(i, j, k, l, size))
    exact(And::intro(outer, And::intro(ordered, fits)))
}

proof fn empty_at_end(i: Nat, m: Nat)
    ensures exists |len: Nat| i + m == i + len && (i + m <= i + m && (m <= m && m <= len))
by {
    exact(checked_end(i, i + m, m, m, i + m, Nat::le_refl(i + m),
        Nat::le_refl(m), Nat::le_refl(i + m)))
}
```

```sh
airr check --offline --proof-report work/extract.airr
```

If you already have two offset equations and explicit lengths, use
`Array::extract_extract_bounded`. It is also available under its original
alias `airr_math::sequence::slice_of_slice`.

## Rearrange a list with repeated elements

`List::Perm(xs, ys)` records how one list can be rearranged into the other.
In `reorder`, reverse the first proof so that the middle list is `ys` in both
steps. AirR infers the three lists. The element type `A: Type(_)` can live
in any type universe. The proof needs no equality test on elements.

`work/permutation.airr`

```rust
use airr_math::List::Perm::{refl, rfl, symm, trans}

proof fn reorder<A: Type(_)>(xs: List<A>, ys: List<A>, zs: List<A>)
    requires h: List::Perm(ys, xs)
    requires k: List::Perm(ys, zs)
    ensures List::Perm(xs, zs)
by { exact(trans(symm(h), k)) }

proof fn keep(xs: List<Nat>)
    ensures List::Perm(xs, xs)
by { exact(trans(refl(xs), rfl)) }

proof fn twice<A: Type>(x: A, y: A, tail: List<A>)
    ensures List::Perm(
        List::cons(x, List::cons(x, List::cons(y, tail))),
        List::cons(y, List::cons(x, List::cons(x, tail))))
by {
    exact(List::Perm::trans(List::Perm::cons(x, List::Perm::swap(y, x, tail)),
        List::Perm::swap(y, x, List::cons(x, tail))))
}
```

```sh
airr check --offline --proof-report work/permutation.airr
```

- `refl(xs)` names the list. `rfl` infers it from the goal.
- `List::Perm::nil` relates two empty lists. Write `List::nil(Nat)` to specify
  the element type when both lists are empty.
- `List::Perm::cons(x, h)` adds the same head to both lists in `h`.
- `List::Perm::swap(y, x, tail)` moves `y` ahead of `x`. In `twice` two swaps
  move it past both copies of `x`.
- `List::Perm::trans(h, k)` joins two steps. The imported `trans` forwards
  its arguments to this constructor.

Try `trans(h, k)` in `reorder`. The first step ends at `xs` and the next
starts at `ys`, so the proof fails.

The [symmetry proof](../../airr_math/src/Init/Data/List/Perm.airr) uses
`induction(h)` with branches `nil`, `cons`, `swap` and `trans`. In the last
branch the two induction hypotheses must be used in reverse order.
Use `cases(h)` to get the same fields without the induction hypotheses.
Both commands currently require two distinct list variables as the indices
of `List::Perm`. The element type can be `Nat`, `Int` or a type parameter.

For occurrence counts, use `airr_math::List::Perm::{count_symm, count_trans}`.
The aliases `airr_math::sequence::{perm_count_symm, perm_count_trans}` still work.
Count whole records when checking a permutation. Distinct records can share a key.

## Count comparisons in a full bubble sort

A prefix sum `s(n)` starts at zero and adds `f(k)` when the length grows
from k to k + 1. Its indices run from 0 through n − 1. The lemma
`sum_range_succ` connects this convention to the [inclusive sum](../proofs/15-induction.md)
by proving `s(Nat::succ(n)) == Nat::sum_from_zero(f, n)`.

In a [bubble sort](../by-example/06-sort.md) that runs every pass, adding
one item to a list of length k adds k comparisons. For five items the
passes use 4 + 3 + 2 + 1 comparisons. The library proves the count for
all lengths using the identity `2 * comparisons(n) + n == n * n`.

`work/cost.airr`

```rust
use airr_math::sum::{comparisons, twice_comparisons}

const assert comparisons(0) == 0
const assert comparisons(1) == 0
const assert comparisons(5) == 10

proof fn full_passes(n: Nat)
    ensures 2 * comparisons(n) + n == n * n
by { exact(twice_comparisons(n)) }
```

```sh
airr check --offline --proof-report work/cost.airr
```

Changing the count in the goal to `comparisons(Nat::succ(n))` includes
one extra pass. The checker rejects that endpoint. If the sort stops early,
the formula gives an upper bound.

## Find a Lean declaration

The [package root](../../airr_math/src/lib.airr) exports short names.
To find the implementation, follow the defining Lean module under
`airr_math/src` and change the extension to `.airr`. Only ported modules
have implementations. Proof reports use the full defining path, even
when you import a shorter name.

| Lean declaration | AirR import after `airr_math::` | Source |
| --- | --- | --- |
| `Nat.pow_add` | `Nat::pow_add` | [Init.Data.Nat.Lemmas](../../airr_math/src/Init/Data/Nat/Lemmas.airr) |
| `pow_add` | `pow_add` | [Mathlib.Algebra.Group.Monoid](../../airr_math/src/Mathlib/Algebra/Group/Monoid.airr) |
| `Function.Injective.comp` | `Function::Injective::comp` | [Init.Data.Function](../../airr_math/src/Init/Data/Function.airr) |
| `Set.Subset.trans` | `Set::Subset::trans` | [Mathlib.Data.Set.Basic](../../airr_math/src/Mathlib/Data/Set/Basic.airr) |
| `Nat.forall_lt_iff_fin`, `Nat.exists_lt_iff_fin` | `Nat::{forall_lt_iff_fin, exists_lt_iff_fin}` | [Mathlib.Data.Fin.Basic](../../airr_math/src/Mathlib/Data/Fin/Basic.airr) |
| `Nat.ModEq.add` | `Nat::ModEq::add` | [Mathlib.Data.Nat.ModEq](../../airr_math/src/Mathlib/Data/Nat/ModEq.airr) |
| `Finset.mul_sum` | `Finset::mul_sum` | [Mathlib.Algebra.BigOperators.Ring.Finset](../../airr_math/src/Mathlib/Algebra/BigOperators/Ring/Finset.airr) |

Earlier imports such as `nat::lt_add_right_of_lt`, `function::injective_comp`
and `rat::Rat` still work. Check the signature before porting a proof.
For example, `Nat::ModEq::add` takes explicit witnesses for equal residues,
and `Finset::mul_sum` takes a sum over a range and its recurrence laws.

For a predicate `P: fn(Nat) -> Prop` over `Subtype<initial(n)>`, replace
`Nat::forall_lt_iff_fin(n, P)` with `Set::forall_lt_iff_initial(n, P)` and
`Nat::exists_lt_iff_fin(n, P)` with `Set::exists_lt_iff_initial(n, P)`.
The [finite index examples](#carry-a-window-bound-with-the-index) show
both forms.

If you previously enabled `int-algebra`, use the [extension package](#expand-a-square-over-integers)
for `Int` and `rat::laws`. The real specialization of `pow_add` moved to
`airr_math_with_lean::Real::pow_add`. The name `airr_math::pow_add` now
selects the monoid law.
