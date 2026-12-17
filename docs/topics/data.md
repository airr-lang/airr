# Which shop earned the most?

After [04 · Errors](../by-example/04-errors.md) · [Core setup](../README.md#setup) for row selection. The grouped example also builds the [Polars adapter](../../airr_dataframe/). Allow time and disk space for its Rust dependencies.

## Select the same row twice

How do you keep shop names aligned with quantities when the requested positions are out of order?

`work/rows.airr`

```rust
use std::table::Rows
use std::table::take

pub struct Orders {
    pub shop: Vec<String>
    pub qty: Vec<i64>
}

pub fn take_orders(orders: Orders, positions: Vec<i64>) raises AssertionError | IndexError -> Orders {
    rows := Rows(source_len = length(orders$shop), positions = positions)
    Orders(shop = take(orders$shop, rows), qty = take(orders$qty, rows))
}

orders := Orders(shop = c(s"East", s"South", s"West"), qty = c(4, 7, 9))
selected := take_orders(orders, c(2, 0, 2))
print(selected$shop)
print(selected$qty)
```

```sh
airr run --offline work/rows.airr
```

Expect `["West", "East", "West"]` and `[9, 4, 9]`. One `Rows` describes the source length and zero-based positions for both columns. Position 2 appears twice. Try position 3 to trigger an index error.

## Group six orders

Watch the [missing values](../glossary.md#missing-values). One order has no shop name and another has no price.

Create the following two files under `work/data`. Keep the directory depth so the local package path resolves from the manifest.

`work/data/AirR.toml`

```toml
[package]
name = "orders"

[dependencies]
airr_dataframe = { path = "../../airr_dataframe" }
```

`work/data/src/main.airr`

```rust
use airr_dataframe::{data_frame, Table}
use airr_dataframe::expr::{n, sum}
use airr_dataframe::bracket::QueryOps
use airr_dataframe::direct::TableOps
use airr_dataframe::lazy::LazyOps
use airr_dataframe::pipe as t
use t::*

fn orders() -> Result<Table, String> {
    data_frame(
        shop = c("B", "A", "B", "A", NA, "C"),
        qty = c(2, 1, 3, 2, 2, 4),
        price = c(10, 8, 6, 12, 5, NA)
    )
}

fn show(ref x: Table) -> Result<Null, String> {
    print(x.names())
    print(x.strings("shop")?)
    print(x.integers("orders")?)
    print(x.integers("revenue")?)
    Ok(NULL)
}

sales := orders()?
limit := 2

by_bracket := sales[
    .qty >= limit,
    .(orders = n(), revenue = sum(.qty * .price, na_rm = true)),
    by = .shop
]?
show(by_bracket)?

by_pipe := sales |>
    filter(.qty >= limit)? |>
    group_by(.shop)? |>
    summarise(orders = n(), revenue = sum(.qty * .price, na_rm = true))?
show(by_pipe)?

kept := sales.filter(.qty >= limit)?
groups := kept.group_by(.shop)?
by_direct := groups.summarise(orders = n(), revenue = sum(.qty * .price, na_rm = true))?
show(by_direct)?

plan := (sales.lazy().filter(.qty >= limit)
    .group_by(.shop)
    .summarise(orders = n(), revenue = sum(.qty * .price, na_rm = true)))
by_lazy := plan.collect()?
show(by_lazy)?
```

```sh
airr check work/data/src/main.airr
airr run work/data/src/main.airr
```

Read `.qty >= limit` as a comparison between a column expression and the local number 2. The second order has quantity 1 and drops out. For B, compute `2 * 10 + 3 * 6`. The script prints the same columns four times. Compare by shop.

| Shop | Orders | Revenue |
| --- | ---: | ---: |
| B | 2 | 38 |
| A | 1 | 24 |
| missing (`None`) | 1 | 10 |
| C | 1 | 0 |

Brackets combine the filter, aggregation and key. The pipe names those steps in order. Methods give intermediates names you can inspect. The lazy version collects a plan at the end.

`NA` marks a missing cell. The missing shop forms its own group. For C, `n()` counts the row while `na_rm = true` drops its missing product from the sum. `NULL` is the return value inside `Ok` when `show` finishes. Floating-point `NaN` is a numeric value with separate comparison rules. Do not rely on missing-cell removal to filter it.

Change `limit` to 3. Only B and C remain. B now has one order worth 18. Check all four outputs before changing a query.
