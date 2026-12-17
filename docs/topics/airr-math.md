# Reuse proofs and tactics from airr_math

Start with the [core build](../README.md#setup) and a fresh `work` directory.
Turn off the default `real` feature to use the native modules and [tactics](../glossary.md#tactic) without [Lean or Mathlib](../glossary.md#lean).
For real numbers, follow the [Mathlib setup](../proofs/30-real-powers.md#reuse-the-proof-from-airr_math) instead.

`work/AirR.toml`

```toml
[package]
name = "bounds"
version = "0.1.0"

[dependencies]
airr_math = { path = "../airr_math", default-features = false }

[proof]
axioms = "airr-strict"
```

An index in the first `n` entries stays valid if you append `k` entries.
When the new length is an arbitrary `end`, you need a bound relating it to `n`.

`work/bounds.airr`

```rust
use airr_math::nat::lt_add_right_of_lt
use airr_math::tactic::{apply_then_trivial, solve_by_elim, trivial}

proof fn append(i: Nat, n: Nat, k: Nat)
    requires inside: i < n
    ensures i < n + k
by { exact(lt_add_right_of_lt(i, n, k, inside)) }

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
use airr_math::nat::{weighted_sum_le, weighted_sum_lt, add_sq, pow_two}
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

The [monoid proofs](../../airr_math/src/monoid.airr) take a type, a unit,
multiplication and powers, followed by the values and the laws they need.
For example, `pow_mul` uses associativity and a right unit. To split a
power of a product, `mul_pow_of_commute` also needs a left unit and a
proof that the two factors commute.

Pass a binary operation as two nested closures, such as `|a| |b| a * b`.
Pass a universally quantified law by name. For example, `Nat::mul_one`
supplies `x * 1 == x` for every `x` that the proof uses.

`work/algebra.airr`

```rust
use airr_math::monoid::{pow_mul, mul_pow_of_commute}
use airr_math::nat::mul_assoc
use airr_math::semiring::mul_sum_range

proof fn power_of_power(x: Nat, m: Nat, n: Nat)
    ensures Nat::pow(x, m * n) == Nat::pow(Nat::pow(x, m), n)
by {
    exact(pow_mul(Nat, 1, |a| |b| a * b, |a| |k| Nat::pow(a, k),
        x, m, Nat::mul_one, mul_assoc, Nat::pow_zero, Nat::pow_succ, n))
}

proof fn product_power(x: Nat, y: Nat, n: Nat)
    ensures Nat::pow(x * y, n) == Nat::pow(x, n) * Nat::pow(y, n)
by {
    exact(mul_pow_of_commute(Nat, 1, |a| |b| a * b, |a| |k| Nat::pow(a, k),
        x, y, Nat::one_mul, Nat::mul_one, mul_assoc, Nat::pow_zero, Nat::pow_succ,
        Nat::mul_comm(x, y), n))
}

proof fn cost(sum: fn(fn(Nat) -> Nat, Nat) -> Nat, price: Nat, units: fn(Nat) -> Nat)
    requires empty: forall |g: fn(Nat) -> Nat| sum(g, 0) == 0
    requires push: forall |g: fn(Nat) -> Nat, k: Nat| sum(g, Nat::succ(k)) == sum(g, k) + g(k)
    ensures forall |n: Nat| sum(|i| price * units(i), n) == price * sum(units, n)
by {
    intro(n)
    exact(mul_sum_range(Nat, 0, |a| |b| a + b, |a| |b| a * b,
        sum, price, units, empty, push, Nat::mul_zero(price), Nat::mul_add(price), n))
}
```

```sh
airr check --offline --proof-report work/algebra.airr
```

In `cost`, `sum(g, n)` covers indices from 0 up to but excluding `n`.
At a fixed price you can add up the units before multiplying. Change
`units(i)` to `units(Nat::succ(i))` on the left to see the off-by-one error.

The [sum proofs](../../airr_math/src/semiring.airr) use `map_sum_range`
for any map that preserves zero and addition. Multiplying on the left
gives `mul_sum_range`. Multiplying on the right gives `sum_range_mul`.
Neither step needs commutative multiplication. To split a prefix of
length `m + n`, use `sum_range_append`. Its second part starts at `m`.
For a fixed charge `c` per item, `sum_range_const` gives `c * of_nat(n)`.
Both the constant and mapped sum proofs use `sum_range_unique`. Two
prefixes agree if they start at zero and add the same term at each step.

## Advance the index by two

Suppose a sequence repeats every two entries. A bound on its first
two entries covers the whole sequence. Each step preserves the bound
for one parity, starting at index 0 for even indices and 1 for odd ones.

`work/alternating.airr`

```rust
use airr_math::ordered::two_step_induction

proof fn alternating(f: fn(Nat) -> Nat, bound: Nat)
    requires first: f(0) <= bound
    requires second: f(Nat::succ(0)) <= bound
    requires period: forall |k: Nat| f(Nat::succ(Nat::succ(k))) == f(k)
    ensures forall |n: Nat| f(n) <= bound
by {
    apply(two_step_induction, |i| f(i) <= bound, first, second)
    intro(k)
    intro(ih)
    rw(period(k))
    exact(ih)
}
```

```sh
airr check --offline --proof-report work/alternating.airr
```

Remove `, second` from the `apply` call. The first open goal becomes
`f(Nat::succ(0)) <= bound`. Only the second initial bound covers it.

## Compute exact fractions

[Rat](../../airr_math/src/rat.airr) stores two arbitrary-precision integers.
Use `Rat::ratio(n, d)` for `i64` inputs and `Rat::new(n, d)` for `BigInt`
inputs. Omitting the second argument of `ratio` makes an integer.

`work/fractions.airr`

```rust
use airr_math::rat::Rat
use std::cmp::Ordering

third := Rat::ratio(1, 3)
sixth := Rat::ratio(1, 6)
half := third.add(sixth)
assert_eq(half, Rat::ratio(1, 2))
assert_eq(half.sub(third), sixth)
assert_eq(half.mul(third), sixth)
assert_eq(half.div(sixth), Rat::ratio(3))
assert_eq(half.cmp(sixth), Ordering::Greater)
print(half.numerator())
print(half.denominator())
```

```sh
airr run --offline work/fractions.airr
```

The program prints `1` and `2`. The sum starts as 9/18. The constructor
divides both entries by their greatest common divisor, keeps the denominator
positive and stores zero as 0/1. A zero denominator or division by a zero
fraction raises `DivisionByZeroError`. No floating-point conversion is involved.

## Expand a square over integers

The [integer multiplication proofs](../proofs/07-divisibility.md) use
`propext`. Keep the strict project above and enable `int-algebra` in a
separate project. Both projects work offline.

`work/int/AirR.toml`

```toml
[package]
name = "squares"
version = "0.1.0"

[dependencies]
airr_math = { path = "../../airr_math", default-features = false, features = ["int-algebra"] }

[proof]
axioms = "lean-compatible"
```

`work/int/square.airr`

```rust
use airr_math::int::add_sq

proof fn square(x: Int, y: Int)
    ensures (x + y) * (x + y) == (x * x + x * y) + (x * y + y * y)
by { exact(add_sq(x, y)) }
```

```sh
airr check --offline --proof-report work/int/square.airr
```

The report for `square` lists `"used":["propext"]`. The two copies of
`x * y` are the cross terms, even if a side is negative.

The same sum law works for a debit of two units per item. The empty
sum costs zero by computation. Distributing the charge uses
`Int::mul_add`, which accounts for `propext` in the report.

`work/int/fees.airr`

```rust
use airr_math::semiring::mul_sum_range

proof fn empty_cost() ensures -2 * 0 == 0 by { simp_only() }

proof fn signed_cost(sum: fn(fn(Nat) -> Int, Nat) -> Int, units: fn(Nat) -> Int)
    requires empty: forall |g: fn(Nat) -> Int| sum(g, 0) == 0
    requires push: forall |g: fn(Nat) -> Int, k: Nat| sum(g, Nat::succ(k)) == sum(g, k) + g(k)
    ensures forall |n: Nat| sum(|i| -2 * units(i), n) == -2 * sum(units, n)
by {
    intro(n)
    exact(mul_sum_range(Int, 0, |a| |b| a + b, |a| |b| a * b,
        sum, -2, units, empty, push, empty_cost(), Int::mul_add(-2), n))
}
```

```sh
airr check --offline --proof-report work/int/fees.airr
```

## Prove the fraction sum

Use the [integer project](#expand-a-square-over-integers) for
[fraction proofs](../../airr_math/src/rat/laws.airr). They reason about
integer numerators and denominators. For nonzero denominators, `n/d = a/b`
exactly when `n*b == a*d`. Here `reduce` checks that the numerator and
denominator both have the factor 9.

`work/int/half.airr`

```rust
use airr_math::rat::laws::reduce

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
translates the `BigInt` operations in `Rat::new` and `common_factor`.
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
use airr_math::int::bernoulli

proof fn boundary(n: Nat)
    ensures 1 + Int::ofNat(n) * (-2) <= Int::pow(1 + (-2), n)
by { exact(bernoulli(-2, Int::le_refl(-2), n)) }

proof fn lower_bound(x: Int, n: Nat)
    requires above: -2 < x
    ensures 1 + Int::ofNat(n) * x <= Int::pow(1 + x, n)
by { exact(bernoulli(x, Int::le_of_lt(above), n)) }
```

```sh
airr check --offline --proof-report work/int/bound.airr
```

The [generic proof](../../airr_math/src/ordered.airr) uses
[two-step induction](#advance-the-index-by-two) to multiply the induction
hypothesis by a square. The report lists
no axioms for `ordered::one_add_mul_le_pow` and `propext` for the integer
version. Dropping the bound entirely would fail at `x = -4`, `n = 3`,
where the claim becomes −11 ≤ −27.

## Chain two inclusions

The [set operations](../proofs/04-sets.md) give a short route from the
intersection to the union. Choose the intermediate set A. The two goals are
`A ∩ B ⊆ A` and `A ⊆ A ∪ B`. Applying any function to both sets preserves
the inclusion, even when two inputs can have the same output.

`work/sets.airr`

```rust
use airr_math::set::{subset_trans, inter_subset_left, subset_union_left, image_mono}

proof fn shared<U: Type>(A: Set<U>, B: Set<U>)
    ensures subset(inter(A, B), union(A, B))
by {
    apply(subset_trans, U, inter(A, B), A, union(A, B))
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

With a named `Nat` bound `n`, `Subtype<initial(n)>` pairs a natural
number `i.val` with a proof `i.property` that `i.val < n`. For `n == 0`
there are no such values.
`lookup` packs an index and its bound. `read` uses the same property
starting from a raw index. The predicate `P` only needs the value.

`work/indices.airr`

```rust
use airr_math::nat::{window_index_of_remaining, lt_remaining_iff, quotient_lt_self}
use airr_math::set::{forall_lt_iff_initial, exists_lt_iff_initial}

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

proof fn pivot(lo: Nat, hi: Nat, len: Nat, d: Nat, q: Nat, r: Nat)
    requires size: hi == lo + len
    requires nonempty: 0 < len
    requires divisor: 1 < d
    requires split: len == d * q + r
    ensures lo + q < hi
by {
    smaller: q < len := quotient_lt_self(len, d, q, r, nonempty, divisor, split)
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

## Find the block containing an index

With width 4, index 11 is in block 2, at offset 3. Index 12 starts block 3.
`exists_div_mod` supplies the block q and the offset r together with
`i == width * q + r` and `r < width`. Use them to bound the index.

`work/block.airr`

```rust
use airr_math::nat::{exists_div_mod, div_mod_bounds, div_mod_unique, block_index}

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

## When does narrowing preserve a value?

Split 257 into `256 * 1 + 1`. Keeping only the low byte gives 1.
For any natural number `x`, the low byte equals `x` exactly when `x < 256`.
For a product the same strict bound lets us drop the remainder operation.

`work/casts.airr`

```rust
use airr_math::nat::{remainder_eq_iff_lt, div_mod_of_lt, add_mod_of_carry, narrow_twice}

proof fn byte_fits(x: Nat, hi: Nat, lo: Nat)
    requires split: x == 256 * hi + lo
    requires inside: lo < 256
    ensures lo == x <-> x < 256
by {
    exact(remainder_eq_iff_lt(x, 256, hi, lo, inside, split))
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
use airr_math::sequence::{first_match_unique, prefix_trans, perm_count_trans, perm_count_symm, ordered_at, monotone_comp, slice_of_slice}

proof fn same_hit(P: fn(Nat) -> Prop, i: Nat, j: Nat)
    requires found: P(i)
    requires again: P(j)
    requires left: forall |k: Nat| k < i -> !P(k)
    requires right: forall |k: Nat| k < j -> !P(k)
    ensures i == j
by { exact(first_match_unique(P,i,j,found,again,left,right)) }
```

The other sequence lemmas combine prefix and slice bounds, transport order
through two maps and compare occurrence counts. Count whole records when
checking a permutation. Distinct records can share a key.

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

Browse [logic and quantifiers](../../airr_math/src/logic.airr),
[functions and inverses](../../airr_math/src/function.airr),
[sets and images](../../airr_math/src/set.airr),
[natural numbers](../../airr_math/src/nat.airr), [integers](../../airr_math/src/int.airr),
[sums](../../airr_math/src/sum.airr), [powers](../../airr_math/src/monoid.airr),
[semiring laws](../../airr_math/src/semiring.airr),
[ordered algebra](../../airr_math/src/ordered.airr),
[fractions](../../airr_math/src/rat.airr)
and [tactics](../../airr_math/src/tactic.airr).
