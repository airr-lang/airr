# 09 · How can a valid index be the wrong answer?

[Guide](../README.md) · [← 08 Compile time](08-compile-time.md) · [10 Rust projects →](10-rust.md)

A price lookup should return the **first** matching row. If there is no match, it should tell the caller where to insert a new row. Start with the duplicate quantities from the sort.

`work/bisect.airr`

```rust
use std::python::bisect::{bisect_left, bisect_right}

xs := c(1, 2, 3, 3)
print((bisect_left(xs, 3), bisect_right(xs, 3)))
```

```sh
airr run --offline work/bisect.airr
```

The output is `(2, 4)`. The half-open range `2..4` contains every 3. In Rust the two boundaries are `xs.partition_point(|&x| x < 3)` and `xs.partition_point(|&x| x <= 3)`. AirR's [bisect functions](../../std/src/python/bisect.airr) also assume sorted input. In the next version we make the caller prove that assumption.

## Implement a checked lower bound

The [loop invariants](../glossary.md#invariant) describe the two parts of the array that the search has already ruled out.

`work/search.airr`

```rust
use std::proof::seq::is_sorted

struct Fin(n: Nat) {
    value: Nat,
    proof bounded: value < n,
}

fn binary_search(implicit n: Nat, ref xs: Slice<i64>(n), target: i64)
    -> Result<Fin(n), Fin(n + 1)>
    requires n < i64::MAX
    requires is_sorted(xs)
    ensures match result { Ok(i) => xs[i$value] == target, Err(_) => true }
    ensures forall(k in indices(xs): match result {
        Ok(i) => k >= i$value || xs[k] < target,
        Err(j) => (k < j$value && xs[k] < target) || (k >= j$value && target < xs[k]),
    })
{
    lo := 0
    hi := n
    while lo < hi
        invariant 0 <= lo && lo <= hi && hi <= n
        invariant forall(k in 0..lo: xs[k] < target)
        invariant forall(k in hi..n: target <= xs[k])
        invariant hi == n || target <= xs[hi]
        decreases hi - lo
    {
        mid := lo + (hi - lo) / 2
        if xs[mid] < target { lo = mid + 1 } else { hi = mid }
    }
    if lo < n && xs[lo] == target {
        Ok(Fin(n, lo))
    } else {
        Err(Fin(n + 1, lo))
    }
}

fn lookup(target: i64) -> Result<Fin(3), Fin(4)> {
    i := binary_search(c(1, 3, 5), target)?
    Ok(i)
}

const assert lookup(3) == Ok(Fin(3, 1))
const assert lookup(4) == Err(Fin(4, 2))
const assert lookup(6) == Err(Fin(4, 3))
const assert binary_search(c::<i64>(), 7) == Err(Fin(1, 0))
const assert binary_search(c(1, 3, 3, 5), 3) == Ok(Fin(4, 1))
const assert lookup(i64::MIN) == Err(Fin(4, 0))
const assert lookup(i64::MAX) == Err(Fin(4, 3))
const assert lookup(3).ok() == Some(Fin(3, 1))
const assert lookup(4).ok() == None

print(lookup(3))
print(lookup(4))
print(lookup(6))
print(binary_search(c::<i64>(), 7))
print(binary_search(c(1, 3, 3, 5), 3))
print(lookup(4).ok())
```

```sh
airr check --offline --vc=native --vc-report work/search.airr
airr run --offline work/search.airr
```

```text
Ok(Fin(value = 1))
Err(Fin(value = 2))
Err(Fin(value = 3))
Err(Fin(value = 0))
Ok(Fin(value = 1))
None
```

| Query | Interpretation |
| --- | --- |
| 3 in `[1, 3, 5]` | Hit at 1 |
| 4 in `[1, 3, 5]` | Insert at 2 |
| 6 in `[1, 3, 5]` | Append at 3 |
| 7 in `[]` | Insert at 0 |
| 3 in `[1, 3, 3, 5]` | First hit at 1 |
| `lookup(4).ok()` | Converting to an option discards the insertion point |

Compared with Rust's `Result<usize, usize>`, the two positions now carry different bounds. `implicit n` comes from the slice length. A `Fin(n)` holds a natural number strictly below `n`. A miss may return `n` itself, so its type is `Fin(n + 1)`. The first precondition leaves room for that addition. An empty slice has no valid hit and exactly one insertion point.

## Exclude half the candidates

At loop entry, every index below `lo` contains a smaller value. Every index at or beyond `hi` contains a value at least as large as the target. Sortedness justifies discarding a whole interval after reading `mid`. On equality the search moves `hi` left to `mid` so it can still find an earlier match. The gap `hi - lo` decreases on either branch.

At exit `lo == hi`. The position is the first possible hit. The final guard checks that this is a readable position before indexing. The first `ensures` checks a hit's value. The quantified clause excludes earlier matches and specifies the entire partition on a miss.

## Break one guarantee at a time

Make each edit independently, rerun the check and restore the original line. Each failure is a `VerificationError`.

| Edit | Diagnostic fragment | Repair |
| --- | --- | --- |
| Return `Ok(Fin(n, n))` | `cannot prove finite index` | Return `lo` inside the `lo < n` guard |
| Return `Ok(Fin(n, 0))` | `cannot prove ensures` | Use the position established by the loop. Zero fits the bound in this branch but can point to the wrong value |
| In `lookup` pass `c(1, 5, 3)` | `cannot prove requires` | Supply a sorted input. The [sort](06-sort.md) promises `ensures is_sorted(xs)` and search demands `requires is_sorted(xs)` |

The `const assert` lines check particular calls during compilation. The contracts and loop proof cover every input that satisfies the preconditions.

```sh
airr build --offline --vc=native --emit=rust work/search.airr -o work/search.rs
```

In the emitted program, look for the midpoint arithmetic and comparison. The proof field, `forall` and `is_sorted` do not add a scan before every search.

## Reuse a bound

For a standalone proof exercise, suppose `i < n` and `n <= lenA`. Prove that the index is safe in the full array. This file only needs a static check.

`work/lemma.airr`

```rust
const fn from_local(goal: Goal) -> Option<Expr> {
    for (i in 0..goal.hypothesis_count()) {
        h := goal.hypothesis(i)
        if goal.is_def_eq(h.ty(), goal.target()) {
            return Some(h.term())
        }
    }
    None
}

pub proof fn readA(i: Nat, n: Nat, lenA: Nat)
    requires active: i < n
    requires ha: n <= lenA
    ensures i < lenA
by {
    apply(Nat::lt_trans, active)
    from_local()
  |
    apply(Nat::lt_of_lt_of_le, active)
    from_local()
}
```

```sh
airr check --offline work/lemma.airr
```

`from_local` searches the current hypotheses for the requested fact. The first branch needs `n < lenA`, which is too strong when the lengths agree. The second branch uses a weak second inequality and succeeds. [Try the same bound in Lean](../topics/lean.md#send-one-obligation-to-lean).
