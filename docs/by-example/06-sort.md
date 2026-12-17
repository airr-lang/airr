# 06 · Why did two equal-price orders trade places?

[Guide](../README.md) · [← 05 Contracts](05-contracts.md) · [07 Cost →](07-cost.md)

A buyer placed orders A and C at 20, and B and D at 10. Process lower prices first. At a given price, serve the earlier order first. Can a test that checks all four prices catch a mistake in that last rule?

## Try the complete sort

Save this program in the [work directory](../README.md#setup). The first two functions require a [`TotalPreorder`](../glossary.md#totalpreorder), a comparison that can rank any pair and allows distinct orders to tie. Start reading at `struct Order` if you already know the algorithm.

`work/sort.airr`

```rust
use std::cmp::TotalPreorder
use std::proof::seq::{is_sorted, max_at_end, settled}
use std::proof::order::{extend_max, extend_settled, sorted_of_settled as finish}

fn bubble_pass<U: TotalPreorder>(implicit n: Nat, mut xs: Slice<U>(n), end: i64)
    requires 0 <= end && end <= n
    requires settled(xs, end)
    ensures xs.len() == old(xs).len()
    ensures StablePermutation(old(xs), xs)
    ensures settled(xs, end)
    ensures max_at_end(xs[0..end])
    ensures forall(k in end..n: xs[k] == old(xs)[k])
{
    if end > 0 {
        right := 1
        while right < end
            invariant 1 <= right && right <= end
            invariant Permutation(old(xs), xs)
            invariant settled(xs, end)
            invariant max_at_end(xs[0..right])
            invariant forall(k in end..n: xs[k] == old(xs)[k])
            decreases end - right
        {
            if !xs[right - 1].le(xs[right]) {
                xs.swap(right - 1, right)
                proof { swapped: max_at_end(xs[0..right + 1]) := by { auto() } }
            } else {
                proof { extended: max_at_end(xs[0..right + 1]) := by { apply(extend_max) } }
            }
            right = right + 1
        }
    }
}

pub fn bubble_sort<T: TotalPreorder>(mut xs: Vec<T>)
    ensures xs.len() == old(xs).len()
    ensures StablePermutation(old(xs), xs)
    ensures is_sorted(xs)
{
    end := xs.len()
    while end > 1
        invariant 0 <= end && end <= xs.len()
        invariant Permutation(old(xs), xs)
        invariant settled(xs, end)
        decreases end
    {
        bubble_pass(mut xs, end)
        end = end - 1
        proof { next: settled(xs, end) := by { apply(extend_settled) } }
    }
    proof { done: is_sorted(xs) := by { apply(finish, end = end) } }
}

struct Order { price: i64, label: String }

impl TotalPreorder for Order {
    fn le(ref self, ref other: Order) -> bool { self.price <= other.price }
    proof fn total(a: Self, b: Self) by { auto() }
    proof fn transitive(a: Self, b: Self, c: Self) by { auto() }
}

xs := c(Order(price=20, label="A"), Order(price=10, label="B"),
        Order(price=20, label="C"), Order(price=10, label="D"))
bubble_sort(mut xs)
print((xs[0].price, xs[1].price, xs[2].price, xs[3].price))
print((xs[0].label, xs[1].label, xs[2].label, xs[3].label))
```

```sh
airr check --offline --vc=native --vc-report work/sort.airr
airr run --offline work/sort.airr
```

The check succeeds. The native report includes `trusted_z3=0`. The script prints

```text
(10, 10, 20, 20)
("B", "D", "A", "C")
```

The four labels are the observation for this input. The three `ensures` clauses on `bubble_sort` cover every input for which the declared order laws hold.

## Break just one comparison

In `bubble_pass`, change `if !xs[right - 1].le(xs[right]) {` to `if xs[right].le(xs[right - 1]) {`. Leave both `StablePermutation` clauses in place and repeat the check.

```text
VerificationError  ...  bubble_pass: cannot prove stable exchange
```

For prices 20 and 20, the original condition is false and the replacement is true. In Rust, the corresponding change is from `left.price > right.price` to `right.price <= left.price`. The second version moves a later order ahead of an earlier one.

To **observe** the bug, temporarily replace **both** occurrences of `StablePermutation` with `Permutation`. Repeat the same check and run. The weaker contract passes.

```text
(10, 10, 20, 20)
("D", "B", "C", "A")
```

Both pairs reversed. A price-only test would pass. Restore both stability clauses and the original strict comparison. Check and run again before continuing.

## What each claim buys you

| Claim | What it rules out | A mistake it still permits |
| --- | --- | --- |
| Same length and `is_sorted(xs)` | A missing slot or an inversion | Replacing `[3, 1, 2, 3]` by `[1, 1, 1, 1]` |
| Also `Permutation(old(xs), xs)` | Losing or duplicating a value | Swapping two orders at the same price |
| Also `StablePermutation(old(xs), xs)` | Reversing equivalent elements | A correct but unnecessarily expensive algorithm |

`old(xs)` denotes the value at function entry. `TotalPreorder` lets distinct orders compare equivalent. If both `a.le(b)` and `b.le(a)` hold, their prices agree. Their labels can differ. The two `proof fn` bodies discharge totality and transitivity for this price comparison.

## Build the proof from one pass

A single exchange preserves all other positions. Check this smaller contract on its own.

`work/exchange.airr`

```rust
pub fn exchange(implicit n: Nat, mut xs: Slice<i64>(n), i: i64)
    requires 0 <= i && i + 1 < n
    ensures xs.len() == old(xs).len()
    ensures xs[i] == old(xs)[i + 1]
    ensures xs[i + 1] == old(xs)[i]
    ensures forall(k in indices(xs): k != i && k != i + 1 -> xs[k] == old(xs)[k])
    ensures Permutation(old(xs), xs)
{
    xs.swap(i, i + 1)
}
```

```sh
airr check --offline --vc=native --vc-report work/exchange.airr
```

That establishes a permutation. The exchange has no price guard, so it makes no stability promise. Now run one pass.

`work/pass.airr`

```rust
xs := c(3, 2, 1)
for (right in 1..xs.len()) {
    if xs[right - 1] > xs[right] {
        xs.swap(right - 1, right)
    }
}
print(xs)
```

```sh
airr run --offline work/pass.airr
```

The result is `[2, 1, 3]`. The maximum is in its final slot even though the first two elements remain inverted.

| Point in the full sort | Active prefix | Settled suffix |
| --- | --- | --- |
| Start | 3, 2, 1 | empty |
| After pass 1 | 2, 1 | 3 |
| After pass 2 | 1 | 2, 3 |

The inner loop maintains `max_at_end(xs[0..right])`. Each comparison either moves the larger element right or leaves the larger or equivalent right element in place. The two local `proof` blocks establish that same fact for a prefix one slot longer.

The outer loop maintains `settled(xs, end)`. Every position at or beyond `end` dominates all earlier positions. The pass leaves those slots untouched. After decrementing `end`, `apply(extend_settled)` joins the new maximum to the suffix. At most one element remains active when `finish` establishes sortedness. Both `decreases` expressions shrink toward zero. See the [order lemmas](../../std/src/proof/order.airr).

## Inspect the executable work

```sh
airr build --offline --vc=native --emit=rust work/sort.airr -o work/sort.rs
```

Search the generated file for `.swap(` and ` <= `. Follow the nearby `// airr` comments back to the source. The price comparison and exchange survive. `extend_settled` and `StablePermutation` have no runtime calls. [Chapter 07](07-cost.md) checks the cost of the remaining operations.
