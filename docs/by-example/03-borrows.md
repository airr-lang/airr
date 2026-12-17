# 03 · Which name changes the original?

[Guide](../README.md) · [← 02 Median](02-median.md) · [04 Errors →](04-errors.md)

Predict the three numbers printed by this function before you run it.

`work/borrow.airr`

```rust
fn set(mut qty: i64) { qty = 2 }

fn update() {
    x := 1
    y := x
    ref r := x
    set(mut r)
    print((x, y, r))
}
update()
```

```sh
airr run --offline work/borrow.airr
```

You get `(2, 1, 2)`. The ordinary binding `y := x` saves the value 1. The local `ref r := x` keeps a reference to the location. A store through `r` changes `x`. Delete just `ref` and rerun. You now get `(1, 1, 2)`.

Rust uses `fn set(qty: &mut i64) { *qty = 2; }` and `set(&mut x)`. AirR marks the write with `mut` at both the parameter and the call site. Reads and assignments through the reference use ordinary expression syntax.

## A function can return either source

`work/origins.airr`

```rust
fn pick(mut a: i64, mut b: i64, first: bool) -> ref[a, b] i64 {
    if first { a } else { b }
}
fn pair(mut a: i64, mut b: i64) {
    a = 5
    b = 6
}
fn update() {
    x := 1
    y := 2
    z := 3
    ref r := pick(mut x, mut y, true)
    pair(mut r, mut z)
    print((x, y, z))
}
update()
```

```sh
airr run --offline work/origins.airr
```

The result is `(5, 2, 6)`. Change `true` to `false` and it becomes `(1, 5, 6)`. The return annotation `ref[a, b]` lists every parameter that may supply the returned location. Both parameters permit writing, so `r` can be passed to `pair` for an update.

Restore `true`, then try `pair(mut r, mut y)`. Run `airr check --offline work/origins.airr`. The diagnostic includes `overlapping borrow`. At the call site the checker accounts for both possible sources even when you know which branch will run. Use the independent `z` again, or make the two updates in separate calls.

## A view can outlive its storage

`work/slice.airr`

```rust
#[panic]
fn demo() {
    xs := c(1, 2, 3)
    ref part := xs[0..2]
    part[0] = 9
    print(xs)
    print(part[0])
    xs.push(4)
}
demo()
```

```sh
airr run --offline work/slice.airr
```

The range `0..2` includes positions 0 and 1. You see `[9, 2, 3]` and `9`. Now move `xs.push(4)` above `print(part[0])`. Run `airr check --offline work/slice.airr`.

```text
BorrowError  ...  borrowed vector element may have been invalidated
```

Growing the vector may move the backing storage. Finish reading the slice before the push, or borrow a new slice afterwards. To keep an independent snapshot, take `part.to_vec()` before the push. The next chapter explains why this example declares `#[panic]`.
