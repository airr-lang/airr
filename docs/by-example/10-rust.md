# 10 · Keep a Rust crate and migrate one calculation

[Guide](../README.md) · [← 09 Search](09-search.md) · [Rust quick reference](../rust.md)

Your crate already parses symbols and looks up prices asynchronously. Move only the multiplication and error handling to AirR. Keep the Rust library callable by its current clients.

## Keep the two manifests separate

Create the directories below under the checkout. The empty Cargo workspace makes this example its own project. Use a fresh directory so an existing lock file or parent workspace cannot change the example.

```sh
mkdir -p work/trade/src work/trade/logic work/trade/orders/src
```

Cargo owns the Rust crate and its Rust dependencies.

`work/trade/Cargo.toml`

```toml
[package]
name = "order-reader"
version = "0.1.0"
edition = "2024"

[workspace]
```

`work/trade/src/lib.rs`

```rust
pub fn symbol(line: &str) -> &str {
    line.split(',').next().unwrap_or_default()
}

pub async fn price(symbol: &str) -> Result<i64, String> {
    match symbol {
        "AIR" => Ok(21),
        _ => Err(format!("unknown symbol {symbol}")),
    }
}
```

AirR owns the local `orders` package and its import name. Both root manifests describe the same project.

`work/trade/AirR.toml`

```toml
[package]
name = "order-reader"
version = "0.1.0"

[dependencies]
orders = { path = "orders" }
```

`work/trade/orders/AirR.toml`

```toml
[package]
name = "orders"
version = "0.1.0"
```

`work/trade/orders/src/lib.airr`

```rust
pub fn total(price: i64, quantity: i64) raises OverflowError -> i64 {
    price * quantity
}

#[panic]
pub fn total_or_panic(price: i64, quantity: i64) -> i64 {
    total(price, quantity).unwrap()
}
```

## Borrow the symbol until the lookup completes

`work/trade/logic/main.airr`

```rust
use orders

async fn quote(line: String, quantity: i64) raises String -> i64 {
    ref symbol := crate::symbol(line)
    pending := crate::price(symbol)
    price := pending.await?
    orders.total(price, quantity).map_err(|_| "overflow")?
}

print(quote("AIR,buy", 2).await)
print(quote("XYZ,buy", 2).await)
print(quote("AIR,buy", 9223372036854775807).await)
```

```sh
airr run work/trade/logic/main.airr
airr build --emit=rust work/trade/logic/main.airr -o work/trade.rs
```

```text
Ok(42)
Err("unknown symbol XYZ")
Err("overflow")
```

The lookup returns 21 for AIR. Multiplication by two succeeds. XYZ fails before multiplication. The last call succeeds at lookup but its product cannot fit in `i64`.

`crate::symbol` and `crate::price` refer to the current Rust library. `use orders` imports the separate AirR dependency. `pending.await?` waits for the Rust future and propagates a lookup error. The `map_err` call translates only the multiplication error. The final script prints each `Result` so all three calls execute.

Search `work/trade.rs` for `for<'a> fn(&'a str) -> &'a str` and `.await?`. The function type records the link between the lifetime of the line and that of the returned symbol. This signature check alone makes no promise about copies inside the generated adapter.

## Try changing the line too early

Insert `line = "changed"` just before `price := pending.await?`.

```sh
airr check --offline work/trade/logic/main.airr
```

Expect `BorrowError` mentioning `line`. The pending lookup can still use the borrowed symbol. Remove the assignment or wait until the borrow is finished.

As a second, independent experiment, replace the final expression inside `quote` with `orders.total_or_panic(price, quantity)`. The check reports `EffectError`. The wrapper allows a panic and `quote` defaults to `no_panic`. Restore the fallible `orders.total` call to retain a recoverable overflow error.
