# 02 · What is the median after filtering?

[Guide](../README.md) · [← 01 Scripts](01-scripts.md) · [03 Borrowing →](03-borrows.md)

An order qualifies if it has at least two units. Find the median quantity without rearranging the qualifying orders. Use the same four rows as in chapter 01.

`work/median.airr`

```rust
use std::python::statistics::median

qty := vec![3, 1, 2, 3]
kept := qty.into_iter().filter(|n| n >= 2).collect()
print(kept)
print(median(kept)?)
print(kept)
```

```sh
airr run --offline work/median.airr
```

```text
[3, 2, 3]
3.0
[3, 2, 3]
```

The middle element in input order is 2. The middle of the *sorted* values `[2, 3, 3]` is 3. Printing the vector twice checks that the original order survives.

The Rust filter would be `qty.into_iter().filter(|n| *n >= 2).collect::<Vec<_>>()`. AirR reads `n` directly in the comparison. The [median declaration](../../std/src/python/statistics.airr) takes `ref data: Vec<T>`. Pass `kept` directly, much as you would pass `&kept` in Rust. The call borrows the vector and returns `Result<f64, String>`. The `std::python` module ships with AirR and this example runs without Python.

## Raise the threshold

Change `n >= 2` to `n >= 4` and run again. You get `[]`, then a nonzero exit with `ResultError` and `statistics requires at least one value`. The `?` propagates the failure before the second print.

If an empty batch is normal, handle the error at the call site.

`work/empty.airr`

```rust
use std::python::statistics::median

qty := vec![3, 1, 2, 3]
kept := qty.into_iter().filter(|n| n >= 4).collect()
match median(kept) {
    Ok(value) => println!("{value}"),
    Err(message) => println!("{message:?}"),
}
```

```sh
airr run --offline work/empty.airr
```

This time the program prints `"statistics requires at least one value"` and exits successfully. The `:?` keeps the quotes. Both `println!` calls return `()`, so the arms agree even though they display different types.

`print(x)` returns `x`. To keep using it, end each arm with `()`, as in `{ print(value); () }`. This also works inside a default `no_panic` function where `println!` would require permission to panic.

Change the threshold back to 2 for `3`. For an even-length batch, use `vec![3, 2]` and expect `2.5`. The numeric adapter requires finite floats or integers exactly representable as `f64`.
