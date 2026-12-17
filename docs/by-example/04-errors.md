# 04 · Skip a bad order or stop the batch?

[Guide](../README.md) · [← 03 Borrowing](03-borrows.md) · [05 Contracts →](05-contracts.md)

The second order has a negative quantity. Should the third one still run? Keep the validation rule in one function and decide at the call site.

`work/qty.airr`

```rust
fn quantity(n: i64) raises String -> i64 {
    if n < 0 { raise s"negative quantity" }
    n
}

for (n in vec![2, -1, 4]) {
    match quantity(n) {
        Ok(value) => println!("{value}"),
        Err(message) => println!("{message:?}"),
    }
}
```

```sh
airr run --offline work/qty.airr
```

```text
2
"negative quantity"
4
```

`raises String -> i64` gives callers a `Result<i64, String>`. In Rust, the negative branch would use `return Err("negative quantity".to_owned());` and the successful branch would return `Ok(n)`. Here `raise` exits the function with an error. The final `n` supplies the successful value. The `s` prefix produces an owned string.

## Stop at the first error

Replace the entire `for` loop with this one.

```rust
for (n in vec![2, -1, 4]) {
    print(quantity(n)?)
}
```

Run the same command. Expect `2` on standard output, then `ResultError` with `negative quantity` and exit status 1. The `?` exits the script before printing a value for the bad row or processing the final row. Restore the `match` to handle each row independently.

## Declare the possible effects

Try this file with `airr check --offline work/overflow.airr`. **Expected rejection**.

`work/overflow.airr`

```rust
fn charge(qty: i64, price: i64) -> i64 { qty * price }
```

`EffectError` reports an undeclared `OverflowError`. Give the function the return declaration `raises OverflowError -> i64` and handle the result as in [chapter 01](01-scripts.md). A function defaults to `no_panic`. Use `#[panic]` when a function deliberately permits a panic, for example when it calls a potentially panicking operation such as vector growth. A script without `main` allows panics by default. Put `#![no_panic]` at the top to opt into checking its top-level statements. An explicit `main` follows the function rules.

## Does the error path allocate?

`work/effects.airr`

```rust
#[pure]
#[no_alloc]
pub fn checked(n: i64) -> Result<i64, i64> {
    if n < 0 { Err(1) } else { Ok(n) }
}
```

```sh
airr check --offline --vc=native --vc-report work/effects.airr
```

Look for `scope=all_paths heap_allocations=0 pure=true`. The integer error code fits in the result itself. Change the return type to `Result<i64, String>` and `Err(1)` to `Err(s"bad")`. The same check now reports `EffectError` with `cannot verify storage or cleanup for String`.

A pure function can build a value locally. A caller-visible write or a print would break purity. Zero allocation is a separate promise covering errors as well as successes. Restore the integer code to keep both promises, or remove `#[no_alloc]` if you want to return owned text.
