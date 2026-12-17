# Database development · Which rows belong to a duplicate key?

[Use cases](README.md) · [Core setup](README.md#setup) · [Reading AirR](README.md#reading-airr)

A small index stores one entry per row. Three entries have key 4. Returning the first hit would lose two rows. Continuing until the key changes works, but can we find both ends without walking through every duplicate?

| Index position | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| Key | 2 | 4 | 4 | 4 | 7 |
| Row ID | A | B | C | D | E |

## Which side owns a tie?

Positions start at zero. For key 4, `lower` finds the first key **at least** 4 at position 1. `upper` finds the first key **greater than** 4 at position 4. Write the answer as `1..4`. This range includes position 1 and stops just before position 4, so it selects B, C and D. If a search runs out of keys, it returns the length of the index.

## How do we read the search code?

Start with `lower`. It looks at the middle key and rules out a block of positions each time. The first middle position is 2. Its key is 4, so an earlier match is possible. Keep looking to the left. When you reach `upper`, watch what changes on a tie.

| AirR expression | Meaning in this index |
| --- | --- |
| `implicit n: Nat` | AirR infers the length, a nonnegative integer. Here `n` is 5. |
| `ref xs: Slice<i64>(n)` | Borrow a view of those five integer keys without copying them. `xs[2]` reads the third key. |
| `requires n < i64::MAX` | The length must be smaller than the largest signed 64-bit integer. Even a boundary at position `n` fits in the return type. |
| `requires is_sorted(xs)` | The caller must supply keys in nondecreasing order. Ties are allowed. |
| `forall(k in 0..result: xs[k] < key)` | Every position before the returned boundary holds a smaller key. For `result = 1`, only position 0 needs to pass. |
| `while lo < hi` | Keep searching while there are keys between `lo` (included) and `hi` (excluded). |
| `invariant` and `decreases` | Each step must preserve the facts about excluded keys and shrink the number of positions left to search. |

At the bottom, `c(...)` builds a vector. The empty vector `c::<i64>()` needs an explicit element type because it contains no values to infer the type from.

`work/database.airr`

```rust
use std::proof::seq::is_sorted

fn lower(implicit n: Nat, ref xs: Slice<i64>(n), key: i64) -> i64
    requires n < i64::MAX
    requires is_sorted(xs)
    ensures 0 <= result && result <= n
    ensures forall(k in 0..result: xs[k] < key)
    ensures forall(k in result..n: key <= xs[k])
{
    // Search positions lo through hi - 1. Initially all keys are candidates.
    lo := 0
    hi := n
    while lo < hi
        invariant 0 <= lo && lo <= hi && hi <= n
        invariant forall(k in 0..lo: xs[k] < key)
        invariant forall(k in hi..n: key <= xs[k])
        decreases hi - lo
    {
        mid := lo + (hi - lo) / 2
        // A tie can still be the first match. Keep mid as a possible boundary.
        if xs[mid] < key { lo = mid + 1 } else { hi = mid }
    }
    lo
}

fn upper(implicit n: Nat, ref xs: Slice<i64>(n), key: i64) -> i64
    requires n < i64::MAX
    requires is_sorted(xs)
    ensures 0 <= result && result <= n
    ensures forall(k in 0..result: xs[k] <= key)
    ensures forall(k in result..n: key < xs[k])
{
    lo := 0
    hi := n
    while lo < hi
        invariant 0 <= lo && lo <= hi && hi <= n
        invariant forall(k in 0..lo: xs[k] <= key)
        invariant forall(k in hi..n: key < xs[k])
        decreases hi - lo
    {
        mid := lo + (hi - lo) / 2
        // A tie belongs before the upper boundary, so move past it.
        if xs[mid] <= key { lo = mid + 1 } else { hi = mid }
    }
    lo
}

// Print the two boundaries for a hit, a miss and an empty index.
print((lower(c(2, 4, 4, 4, 7), 4), upper(c(2, 4, 4, 4, 7), 4)))
print((lower(c(2, 4, 4, 4, 7), 5), upper(c(2, 4, 4, 4, 7), 5)))
print((lower(c::<i64>(), 4), upper(c::<i64>(), 4)))
```

```sh
airr check --offline --vc=native --vc-report work/database.airr
airr run --offline work/database.airr
```

```text
(1, 4)
(4, 4)
(0, 0)
```

The first pair matches the hand calculation. Key 5 belongs just before row E, so both searches return 4. The range `4..4` contains no positions. For an empty index both searches return 0 without reading a key.

## What proves we found every match?

Each search keeps a candidate interval `[lo, hi)`. The loop records what is already known about every excluded position.

| Search | Below `lo` | From `hi` onward | On equality |
| --- | --- | --- | --- |
| `lower` | Smaller | Greater or equal | Move `hi` to `mid` |
| `upper` | Smaller or equal | Greater | Move `lo` past `mid` |

The caller supplies a sorted slice. That lets one comparison establish a fact about a whole block. The bounds keep `mid` readable while `lo < hi`. The gap `hi - lo` shrinks until the two ends meet.

Read the two checked contracts together. Inside the returned range a key is at least the query and at most the query, so it equals the query. Before the range every key is smaller. After it every key is larger. This argument also handles the largest possible key without ever computing `key + 1`.

## Can a valid position still lose all three rows?

Change `if xs[mid] <= key` in `upper` to `if xs[mid] < key`. Recheck. AirR reports `cannot prove invariant preservation`. The first midpoint for key 4 is position 2. The edit would move `hi` to 2, claiming that all keys from position 2 onward are strictly greater than 4. Position 2 itself disproves that claim.

Restore `<=`. The proofs concern positions in a sorted snapshot. Fetching the row IDs and keeping the index consistent during updates are separate database operations.

For a result type that distinguishes hits from insertion points, see [verified binary search](../docs/by-example/09-search.md).
