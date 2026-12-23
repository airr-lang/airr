# 01 · Turn four orders into a tested program

[Guide](../README.md) · [02 Median →](02-median.md)

A buyer hands you 50 for three items at 12 each. What should the register return? Follow [setup](../README.md#setup) once, then save each listing under its filename.

`work/change.airr`

```rust
let unit_price = 12
quantity := 3
paid := 50
paid = paid - quantity * unit_price
print(paid)
```

```sh
airr run work/change.airr
```

You should see `14`. Change `quantity` to 4 and you should see `2`.

In Rust, the running balance would begin with `let mut paid = 50;`. In AirR, `:=` creates a binding and `=` updates an existing one. `let` declares a read-only binding. Try `paid := paid - quantity * unit_price` on the fourth line. AirR rejects the duplicate declaration. Restore `=`. A misspelling such as `piad = 0` also fails because no binding has that name.

## Count units before charging

The four orders contain 3, 1, 2 and 3 items. Ignore orders smaller than two units. Use the same rule in a script, a test and an executable.

`work/sales.airr`

```rust
fn bill(units: i64, price: i64 = 12) raises OverflowError -> i64 {
    units * price
}

qty := vec![3, 1, 2, 3]
kept := qty.into_iter().filter(|n| n >= 2).collect()
units := kept.iter().fold(0, |sum, n| sum + n)
print(units)
print(bill(price = 12, units = units)?)

#[test]
fn invoice() {
    assert_eq(units, 8)
    assert_eq(bill(8)?, 96)
}
```

```sh
airr check work/sales.airr
airr run work/sales.airr
airr test work/sales.airr
airr build work/sales.airr -o work/sales
./work/sales
```

The check succeeds. The script and executable both print

```text
8
96
```

The test reports `test sales.invoice ... ok` and `1 passed`. The top-level binding `units` is visible to the test. On Windows, use `-o work/sales.exe` and run `.\work\sales.exe`.

- `vec![3, 1, 2, 3]` also has a shorter spelling, `c(3, 1, 2, 3)`. Filtering yields three **orders** but the fold sums eight **units**.
- `bill(8)` uses the default price. At the other call site, named arguments use `=` and can appear in the opposite order from the parameters.
- The multiplication can overflow. `raises OverflowError` makes that failure part of the return type. Both calls use `?` to propagate an error. On success, the test compares the amount with `96`.

Change `>= 2` to `> 2`. The script now prints `6` and `72`. The test catches the missing two-unit order. Restore the inclusive threshold.

You can put statements directly at file scope for a script. If you define `fn main`, move executable statements inside it. The next chapter keeps the same input but asks a question a sum cannot answer.
