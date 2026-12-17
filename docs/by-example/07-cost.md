# 07 · Can an already sorted batch stop after one pass?

[Guide](../README.md) · [← 06 Stable sort](06-sort.md) · [08 Compile time →](08-compile-time.md)

The [original sort](06-sort.md) shrinks the prefix by one slot even if an entire pass made no swaps. What fact would justify stopping immediately?

## Return a fact about the pass

Save the following complete version separately. Keep the same [`TotalPreorder`](../glossary.md#totalpreorder) comparison. Compare the three places that mention `!changed` and `!result`.

`work/counted.airr`

```rust
use std::cmp::TotalPreorder
use std::proof::seq::{is_sorted, max_at_end, settled}
use std::proof::order::{extend_max, extend_settled}

fn bubble_pass<U: TotalPreorder>(implicit n: Nat, mut xs: Slice<U>(n), end: i64) -> bool
    requires 0 <= end && end <= n
    requires settled(xs, end)
    ensures xs.len() == old(xs).len()
    ensures StablePermutation(old(xs), xs)
    ensures settled(xs, end)
    ensures !result -> is_sorted(xs)
    ensures max_at_end(xs[0..end])
    ensures forall(k in end..n: xs[k] == old(xs)[k])
{
    changed := false
    if end > 0 {
        right := 1
        while right < end
            invariant 1 <= right && right <= end
            invariant Permutation(old(xs), xs)
            invariant settled(xs, end)
            invariant !changed -> is_sorted(xs[0..right])
            invariant max_at_end(xs[0..right])
            invariant forall(k in end..n: xs[k] == old(xs)[k])
            decreases end - right
        {
            if !xs[right - 1].le(xs[right]) {
                xs.swap(right - 1, right)
                changed = true
                proof { swapped: max_at_end(xs[0..right + 1]) := by { auto() } }
            } else {
                proof { extended: max_at_end(xs[0..right + 1]) := by { apply(extend_max) } }
            }
            right = right + 1
        }
    }
    changed
}

pub fn bubble_sort<T: TotalPreorder>(mut xs: Vec<T>)
    ensures xs.len() == old(xs).len()
    ensures StablePermutation(old(xs), xs)
    ensures is_sorted(xs)
    resources {
        n := xs.len()
        comparisons <= n * (n - 1) / 2
        swaps <= n * (n - 1) / 2
    }
{
    end := xs.len()
    changed := true
    while changed && end > 1
        invariant 0 <= end && end <= xs.len()
        invariant Permutation(old(xs), xs)
        invariant settled(xs, end)
        invariant !changed -> is_sorted(xs)
        decreases end
    {
        changed = bubble_pass(mut xs, end)
        end = end - 1
        proof { next: settled(xs, end) := by { apply(extend_settled) } }
    }
    proof { done: is_sorted(xs) := by { auto() } }
}

struct Order { price: i64, label: String }

impl TotalPreorder for Order {
    fn le(ref self, ref other: Order) -> bool { self$price <= other$price }
    proof fn total(a: Self, b: Self) by { auto() }
    proof fn transitive(a: Self, b: Self, c: Self) by { auto() }
}

xs := c(Order(price=20, label="A"), Order(price=10, label="B"),
        Order(price=20, label="C"), Order(price=10, label="D"))
bubble_sort(mut xs)
print((xs[0]$price, xs[1]$price, xs[2]$price, xs[3]$price))
print((xs[0]$label, xs[1]$label, xs[2]$label, xs[3]$label))
```

```sh
airr check --offline --vc=native --vc-report work/counted.airr
airr run --offline work/counted.airr
```

The input still gives prices `(10, 10, 20, 20)` and labels `("B", "D", "A", "C")`. The proof covers other inputs too.

1. The inner flag starts false. While it stays false, each observed pair is ordered. The checked prefix is therefore sorted.
2. On return, the prefix covers the active region. The previous suffix is settled. Together these establish `!result -> is_sorted(xs)`.
3. The outer loop can now stop on either `!changed` or `end <= 1`. In Rust the control flow would be a mutable flag and a `while changed && end > 1` loop. The invariant records why leaving the loop is safe.

## Compare the bounds

```sh
airr check --offline --vc=native --vc-report work/sort.airr
airr check --offline --vc=native --vc-report work/counted.airr
```

Look for `VC resources function=bubble_sort`. For the original, the report uses `comparisons = n * (n - 1) / 2`. Every pass of width `w` compares `w - 1` neighboring pairs. For early exit the report uses `<=`. Some passes may never start.

Change only the comparison clause in `resources` to `comparisons <= n`. Expect `VerificationError` with `at n=4 the verified bound is 6 > 4`. Four values in descending order need three comparisons, then two, then one. Restore the triangular bound. The report counts comparisons and swaps. Measure elapsed time separately.

## Measure the sorted case

Copy the two programs to `work/measure-sort.airr` and `work/measure-counted.airr`. In each copy replace everything from `struct Order` to the end with

```rust
xs := (0..1000).collect()
bubble_sort(mut xs)
print(xs[999])
```

Export each to a fresh Cargo directory.

```sh
airr build --offline --vc=native --emit=cargo work/measure-sort.airr -o work/sort-cargo
airr build --offline --vc=native --emit=cargo work/measure-counted.airr -o work/counted-cargo
```

In each exported `src/main.rs`, instrument the generated program after verification. Adding a side effect to `le` itself would change what you asked the checker to verify.

| Location in `fn program` | Rust line to insert |
| --- | --- |
| At the start of the body | `let mut calls = 0u64;` |
| Immediately before the one boolean assignment containing ` <= ` | `calls += 1;` |
| Immediately before `return Ok(());` | `eprintln!("{calls}");` |

```sh
cargo run --quiet --manifest-path work/sort-cargo/Cargo.toml
cargo run --quiet --manifest-path work/counted-cargo/Cargo.toml
```

Both print the last value `999` on stdout. The counts on stderr are `499500` and `999` respectively. These observations describe this sorted input only.

## Where does the zero-allocation claim begin?

In a fresh copy of `work/counted.airr` named `work/storage.airr`, insert these wrappers after the `impl` block.

```rust
#[no_alloc]
fn sort_ints(mut xs: Vec<i64>) { bubble_sort(mut xs) }

fn sort_orders(mut xs: Vec<Order>)
    resources { heap_allocations == 0 }
{
    bubble_sort(mut xs)
}
```

Replace the final top-level `bubble_sort(mut xs)` with `sort_orders(mut xs)`. Add `xs0 := c(2, 1, 0)` and `sort_ints(mut xs0)` on separate lines before the order input.

```sh
airr build --offline --vc=native --resource-report --emit=rust work/storage.airr -o work/storage.rs
```

Check the two `host_effects` lines for `scope=all_paths heap_allocations=0`. Each wrapper receives an existing vector and uses a concrete comparison. These claims exclude constructing the vector, creating labels and printing results. A generic comparator can have different storage requirements, so keep the promises on the concrete wrappers.
