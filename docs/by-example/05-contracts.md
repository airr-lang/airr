# 05 · What can the caller safely read?

[Guide](../README.md) · [← 04 Errors](04-errors.md) · [06 Stable sort →](06-sort.md)

Only the first `n` entries of a buffer are ready. Can we read entry `i`? There are two facts to check. The index must be inside the ready prefix, and the prefix must fit in the actual buffer.

Each fact the checker needs is a [verification condition (VC)](../glossary.md#vc). Here `--vc=native` asks AirR to check them locally. In the report, `trusted_z3=0` means that no condition relied on an answer from the external solver [Z3](../glossary.md#z3).

`work/bounds.airr`

```rust
pub fn read_a(ref a: Vec<i64>, i: i64, n: i64) -> ref i64
    requires 0 <= i && i < n
    requires n <= a.len()
{
    a[i]
}

print(read_a(c(5, 8, 13), 2, 3))
```

```sh
airr check --offline --vc=native --vc-report work/bounds.airr
airr run --offline work/bounds.airr
```

The run prints `13`. The caller must establish each `requires`. Inside the function those facts imply `0 <= i < a.len()`. A single borrowed input lets the checker infer the source of `ref i64`. In Rust, one possible signature for a checked read is `fn read(a: &[i64], i: usize) -> Option<&i64>`. Here the caller has already established the necessary bound.

Change the index from 2 to 3 while leaving `n` at 3. The check reports `read_a: cannot prove requires` at the call. Restore 2. A successful call demonstrates one input. The verified body covers every input satisfying both clauses.

## How much of the slice is left?

For a `usize` offset, `xs.len() - start` gives a `usize`. This conversion
only applies to the length on the left. Ordinary `i64` and `usize`
variables still need an explicit conversion. Check the offset before
subtracting. A window of `count` elements fits if it uses
at most that many elements. Reading one of them also needs `j < count`.

`work/window.airr`

```rust
pub fn remaining(ref xs: Vec<i64>, start: usize) -> usize
    requires start <= xs.len()
    ensures result + start == xs.len()
    ensures start > 0 implies result < xs.len()
{ xs.len() - start }

pub fn window_end(ref xs: Vec<i64>, start: usize, count: usize) -> usize
    requires start <= xs.len()
    requires count <= xs.len() - start
    ensures result == start + count && result <= xs.len()
{ start + count }

pub fn window_at(implicit n: Nat, ref xs: Slice<i64>(n),
                 start: usize, count: usize, j: usize) -> ref i64
    requires start <= xs.len()
    requires count <= xs.len() - start
    requires j < count
    ensures result == xs[start + j]
{ xs[start + j] }
```

```sh
airr check --offline --vc=native --vc-report --emit-vc work/window.json work/window.airr
airr check --offline --vc-report --replay-vc work/window.json work/window.airr
airr build --offline --vc=native --emit=rust-module work/window.airr -o work/window.rs
```

`window_at` returns a reference into the input slice. For `[10, 20, 30]`,
the window starting at 1 with count 2 ends at 3.
Its last local index is 1, which reads 30. Starting at 3 with count 0
is valid too, but there is no index to read. Replace `j < count` with
`j <= count` to see the failed bounds check. Restore `<` before building.

## What happens at 255?

Adding one to `255u8` can signal failure, stop at 255, or wrap to zero.
Choose the operation that fits your caller. Ordinary `x + y` in the body
would require a proof that the sum fits. In `ensures` the sum is mathematical,
so you can describe the overflow case directly.

`work/overflow.airr`

```rust
pub fn low_byte(x: u64) -> u8
    ensures (result as u64) == x % 256
    ensures x <= 255 implies (result as u64) == x
{ x as u8 }

pub fn add_byte(x: u8, y: u8) -> Option<u8>
    ensures match result {
        Some(z) => z == x + y,
        None => x + y > 255
    }
{ x.checked_add(y) }

pub fn clamp_byte(x: u8, y: u8) -> u8
    ensures x + y <= 255 implies result == x + y
    ensures x + y > 255 implies result == 255
{ x.saturating_add(y) }

pub fn wrap_byte(x: u8, y: u8) -> u8
    ensures x + y <= 255 implies result == x + y
    ensures x + y > 255 implies result == x + y - 256
{ x.wrapping_add(y) }
```

```sh
airr check --offline --vc=native --vc-report work/overflow.airr
```

With `checked_add`, use the value inside the `Some` arm. You can also use
`is_some()`, `is_none()` or `unwrap_or(0u8)`. The fallback in `unwrap_or`
is evaluated even on success. Use `match` when only one branch is safe.
The same choices apply to subtraction and multiplication.

The cast in `low_byte` keeps the low eight bits. For example, 257 becomes 1.
See [when narrowing preserves a value](../topics/airr-math.md#when-does-narrowing-preserve-a-value)
for the corresponding natural number proofs.

## Which arithmetic can disappear?

`work/exact.airr`

```rust
#[pure]
#[no_alloc]
pub fn exact(x: i64) -> i64
    requires x < 9223372036854775807
    ensures result == x
{
    (x + 1) - 1
}
```

```sh
airr check --offline --vc=native --vc-report work/exact.airr
airr build --offline --vc=native --emit=rust-module work/exact.airr -o work/debug.rs
airr build --offline --vc=native --release --emit=rust-module work/exact.airr -o work/opt.rs
```

The effect report says `domain=preconditions`. Remove the `requires` line and rerun the check. It reports `VerificationError` with `cannot prove absence of integer overflow`. For `i64::MAX` the intermediate addition overflows before the subtraction could undo it.

Restore the precondition and compare the two files. In `debug.rs`, find `x + 1_i64`. In `opt.rs` the body returns `x` directly. Both keep an assertion containing `ContractError` because a Rust caller can bypass the AirR call-site check.

`ensures result == x` is what the function promises on its domain. The optimization also depends on the proof that intermediate integer operations are safe. Floating-point addition and subtraction can round, so this argument does not transfer to `f64`.

Use `--emit=rust-module` here. `--emit=rust` emits a program starting from the script entry, which can omit an uncalled function. The [scalar ABI](../tools.md#call-a-scalar-function-from-c) rejects this particular entry because it has preconditions.

## Is the contract strong enough?

The decimal digits of 10 sum to 1. Predict what this function returns and whether its contract passes.

`work/digit_sum.airr`

```rust
fn digit_sum(n: i64) -> i64
    requires n >= 0
    ensures 0 <= result && result <= n
    ensures (n - result) % 9 == 0
{
    n
}

print(digit_sum(10))
```

```sh
airr check --offline --vc=native --vc-report work/digit_sum.airr
airr run --offline work/digit_sum.airr
```

The check passes and the script prints `10`. Returning the input satisfies the range, and the difference is always zero. Both `1` and `10` meet the contract for this input.

Add `const assert digit_sum(10) == 1` and check again. That catches this mistake on one input.

For inputs from 0 to 99 we can specify the exact answer using the tens and ones digits.

`work/two_digits.airr`

```rust
fn digit_sum(n: i64) -> i64
    requires 0 <= n && n < 100
    ensures result == n / 10 + n % 10
{
    n - 9 * (n / 10)
}

print(digit_sum(10))
```

```sh
airr check --offline --vc=native --vc-report work/two_digits.airr
airr run --offline work/two_digits.airr
```

The check passes and the script prints `1`. Subtracting nine for each ten leaves one for each ten plus the ones digit. Replace the body expression with `n` and check again. The checker reports `counterexample: n=10, result=10`. The contract itself now catches the mistake.

## Can multiplying two remainders overflow?

`work/mul_mod.airr`

```rust
fn mul_mod(a: i64, b: i64) -> i64
    requires a >= 0 && b >= 0
    ensures 0 <= result && result <= 64
    ensures result % 9 == (a * b) % 9
{
    (a % 9) * (b % 9)
}
```

```sh
airr check --offline --vc=native --vc-report --emit-vc work/mul_mod.json work/mul_mod.airr
airr check --offline --vc-report --replay-vc work/mul_mod.json work/mul_mod.airr
```

Each remainder is between 0 and 8. Their product is at most 64, attained when both inputs are 8. Both commands report `trusted_z3=0`. Replay recomputes the bounds locally. Try lowering the upper bound to 63 and check again.

The second postcondition checks that reducing the factors first preserves
the final remainder. Change the modulus on the right to 8. With `a = 1`
and `b = 9` the two remainders would be 0 and 1.

Keep the parentheses. Like Rust, AirR groups `a % 9 * b % 9` as `((a % 9) * b) % 9`. For `a = 8` and `b = i64::MAX`, the multiplication overflows before the final remainder.

The local checker also knows that `x * x >= 0` in a contract, even when `x` may be negative. Computing `x * x` in the function body still needs an overflow check. For example, `requires -8 <= x && x <= 8` is enough to reuse the result bounds above.

## How does signed division round?

Rust rounds the quotient toward zero. For `-7 / 3` the quotient is `-2`
and the remainder is `-1`. Both `/` and `%` need the overflow check, even
though the mathematical remainder for `i64::MIN % -1` would be zero.
The bounds in `ensures` use mathematical integers, so `0 - y` also works
when `y` is `i64::MIN`.

`work/signed.airr`

```rust
pub fn quotient(x: i64, y: i64) -> i64
    requires y != 0 && (x != i64::MIN || y != -1)
    ensures result * y + x % y == x
    ensures x == -7 && y == 3 implies result == -2
{ x / y }

pub fn residue(x: i64, y: i64) -> i64
    requires y != 0 && (x != i64::MIN || y != -1)
    ensures x >= 0 implies result >= 0
    ensures x <= 0 implies result <= 0
    ensures y > 0 implies 0 - y < result && result < y
    ensures y < 0 implies y < result && result < 0 - y
    ensures x == -7 && y == 3 implies result == -1
{ x % y }
```

## What survives a failed lookup?

`get` borrows an element when the index is valid. Copy its integer value
inside the `Some` arm. In `record` the `?` returns the original error
before the counter changes. Move the increment above `maybe(n)?` and the
error postcondition fails.

`work/lookup.airr`

```rust
pub fn find(ref xs: Vec<i64>, i: usize) -> Option<i64>
    ensures match result {
        Some(v) => i < xs.len() && v == xs[i],
        None => i >= xs.len(),
    }
{
    match xs.get(i) { Some(x) => Some(x), None => None }
}

pub fn maybe(x: i64) -> Result<i64, i64>
    ensures match result { Ok(y) => y == x && x >= 0, Err(e) => e == x && x < 0 }
{
    if x < 0 { return Err(x) }
    return Ok(x)
}

pub fn record(n: i64, mut count: i64) -> Result<i64, i64>
    requires count < i64::MAX
    ensures match result {
        Ok(y) => n >= 0 && y == n && count == old(count) + 1,
        Err(e) => n < 0 && e == n && count == old(count),
    }
{
    x := maybe(n)?
    count = count + 1
    Ok(x)
}
```

The verifier handles standard `Option` and `Result` with integer payloads,
single-expression match arms, and `?` on a binding with the same error
type. Resource contracts require a single exit.

## Which elements survive a push?

Each call to `extend` takes its own entry snapshot. The second call
preserves the first new element because that element is now in its old
prefix. A Rust slice requires `0 <= a <= b <= len`. At `a == b` the copy
is empty. Writing through the offset `a + j` needs a valid local index.

`work/prefix.airr`

```rust
pub fn extend(mut xs: Vec<i64>, x: i64)
    requires xs.len() < i64::MAX
    ensures xs.len() == old(xs).len() + 1
    ensures xs[old(xs).len()] == x
    ensures forall(i in indices(old(xs)): xs[i] == old(xs)[i])
{ xs.push(x) }

pub fn add_two(mut xs: Vec<i64>, a: i64, b: i64)
    requires xs.len() <= i64::MAX - 2
    ensures xs.len() == old(xs).len() + 2
    ensures xs[old(xs).len()] == a && xs[old(xs).len() + 1] == b
    ensures forall(i in indices(old(xs)): xs[i] == old(xs)[i])
{
    extend(mut xs, a)
    extend(mut xs, b)
}

pub fn window(ref xs: Vec<i64>, a: i64, b: i64) -> Vec<i64>
    requires 0 <= a && a <= b && b <= xs.len()
    ensures result.len() == b - a
    ensures forall(i in indices(result): result[i] == xs[a + i])
{ xs[a..b].to_vec() }

pub fn store(mut xs: Vec<i64>, a: i64, b: i64, j: i64, x: i64)
    requires 0 <= a && a <= b && b <= xs.len() && 0 <= j && j < b - a
    ensures xs.len() == old(xs).len()
    ensures xs[a..b][j] == x
    ensures forall(i in indices(xs): i != a + j implies xs[i] == old(xs)[i])
{ xs[a + j] = x }
```

```sh
airr check --offline --vc=native --vc-report work/signed.airr
airr check --offline --vc=native --vc-report work/lookup.airr
airr check --offline --vc=native --vc-report work/prefix.airr
```

## How many pages fit?

The page width may come from the caller. For `n >= 0` and `w > 0`, the quotient
counts full pages and the remainder counts items in a partial page. For 17
items and width 4 there are four full pages and one extra item.

`work/pages.airr`

```rust
pub fn pages(n: i64, w: i64) -> i64
    requires 0 <= n && 0 < w
    ensures 0 <= result && result <= n
    ensures n <= result * w
    ensures result == 0 || (result - 1) * w < n
{
    full := n / w
    if n % w == 0 { full } else { full + 1 }
}

pub fn block_start(i: usize, n: usize, w: usize) -> usize
    requires 0 < w && i < n / w
    ensures result + w <= n
{
    i * w
}

pub fn tail_len(n: usize, w: usize) -> usize
    requires 0 < w
    ensures result == n % w && result < w
{
    n - (n / w) * w
}
```

```sh
airr check --offline --vc=native --vc-report --emit-vc work/pages.json work/pages.airr
airr check --offline --vc-report --replay-vc work/pages.json work/pages.airr
```

The last two conditions on `pages` say the pages cover all items and one
fewer page would fall short. Products in the contract use mathematical
integers. The body adds one only when there is a partial page, so even
`i64::MAX` items work. Try `(n + w - 1) / w` in the body to see the overflow
obligation. For `block_start`, only a full page permits a read of all `w` items.
Changing `i < n / w` to `i <= n / w` admits the first incomplete or empty page.
The remaining `tail_len(n, w)` items form the final partial page, if any.
