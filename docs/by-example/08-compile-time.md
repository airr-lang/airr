# 08 · What can the compiler calculate before the order arrives?

[Guide](../README.md) · [← 07 Cost](07-cost.md) · [09 Search →](09-search.md)

Each box holds four items. Shipping is free for at least three boxes. Check the packing rule before running the program, and keep an ordinary calculation available at runtime.

`work/packing.airr`

```rust
fn twice(n: i64) -> i64 { n.wrapping_add(n) }
const WIDTH: i64 = twice(2)
const assert WIDTH * WIDTH == 16

const fn shipping(boxes: i64) -> i64 {
    const assert boxes > 0
    const if boxes >= 3 { 0 } else { 8 }
}

print(twice(5))
print(const { shipping(2) })
print(const { shipping(3) })
```

```sh
airr run --offline work/packing.airr
```

The three lines are `10`, `8` and `0`. AirR can evaluate the ordinary pure `twice` in a constant initializer and call it in a script. An explicit AirR `const fn` runs at compile time. Rust's `const fn` can also be called at runtime, so use an ordinary pure function in AirR if you need both uses.

Set `shipping(2)` to `shipping(0)`. Run `airr check --offline work/packing.airr` and look for `AssertionError`, `const assertion failed` and the call site. Restore a positive count. The check fails before any print can execute.

## Unroll the field selection

The invoice layout is known before either value arrives. Expand the two choices at compile time, leaving the arithmetic to use each runtime argument.

`work/fields.airr`

```rust
struct Costs { base: i64, tax: i64 }

fn total(value: Costs) raises OverflowError -> i64 {
    amount := 0
    const for i in 0..2 {
        const if i == 0 {
            amount = amount + value$base
        } else {
            amount = amount + value$tax
        }
    }
    amount
}

print(total(Costs(base = 10, tax = 3))?)
print(total(Costs(base = 2, tax = 7))?)
```

```sh
airr run --offline work/fields.airr
airr build --offline --emit=rust work/fields.airr -o work/fields.rs
```

The results are `13` and `9`. In the Rust output find the additions for the two calls. There is no runtime loop over field names. The sum can overflow, which is why the function declares `raises OverflowError` and the callers use `?`.

**Current limit.** `const for` accepts an integer range here. A field-reflection loop such as `const for field in reflect.fields(Costs)` is a proposed form. This release reports `const for expects an integer range`. Keep the explicit range and field accesses in runnable code.

## Swap the arguments before evaluating them

`work/digits.airr`

```rust
fn pack(a, b) { a.wrapping_mul(10).wrapping_add(b) }
const fn reverse(a: syntax::Expr, b: syntax::Expr) -> syntax::Expr {
    quote { pack(splice(b), splice(a)) }
}
arg := 3
print(pack(arg, 5))
print(reverse![arg; 5])
```

```sh
airr run --offline work/digits.airr
```

Expect `35` then `53`. Think of a Rust macro that emits a call with the arguments reversed. `quote` builds the syntax of the call and `splice` inserts the caller's expressions. The two-expression template uses a semicolon between arguments. Try a comma in `reverse![arg; 5]` and the compiler reports `no matching expression template`. Restore the semicolon.

Use ordinary functions for value transformations. Reserve templates for changes to the code that will run. For changes to compiler passes, see [native plugins](../topics/plugins.md).
