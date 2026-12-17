# Rust to AirR quick reference

[Guide](README.md) · [Tools](tools.md)

If you know which Rust operation you want, follow the link to a complete AirR program. The fragments below use local names from those programs.

| Rust | AirR | Example |
| --- | --- | --- |
| `let mut n = 3; n = 4;` | `n := 3` then `n = 4` | [Binding and update](by-example/01-scripts.md) |
| `let price = 12;` | `let price = 12` | [Read-only binding](by-example/01-scripts.md) |
| `// comment` | `// comment` or `# comment` | [Change](../examples/basics/change.airr) |
| `vec![3, 1, 2, 3]` | `vec![3, 1, 2, 3]` or `c(3, 1, 2, 3)` | [Filter and fold](by-example/01-scripts.md) |
| `xs.into_iter().filter(\|x\| *x >= 2)` | `xs.into_iter().filter(\|x\| x >= 2)` | [Median](by-example/02-median.md) |
| `fn set(x: &mut i64)` and `set(&mut x)` | `fn set(mut x: i64)` and `set(mut x)` | [Write-back](by-example/03-borrows.md) |
| `let r = &mut x; *r = 2;` | `ref r := x` then `r = 2` | [Local alias](by-example/03-borrows.md) |
| `&xs[0..2]` | `ref part := xs[0..2]` | [Borrowed slice](by-example/03-borrows.md#a-view-can-outlive-its-storage) |
| `()` and `None` | `()` (also `NULL`) and `None` | [Unit-valued match arms](by-example/02-median.md) |
| `Result<i64, String>` | `Result<i64, String>` or a function declaring `raises String -> i64` | [Error paths](by-example/04-errors.md) |
| `return Err("bad".to_owned());` | `raise s"bad"` inside a raising function | [Validation](by-example/04-errors.md) |
| `#[test]` and `assert_eq!(x, y)` | `#[test]` and `assert_eq(x, y)` | [Test a script](by-example/01-scripts.md) |
| `order.price` | `order.price` or `order$price` | [Order comparison](by-example/06-sort.md) |
| `xs.partition_point(\|&x\| x < k)` | `bisect_left(xs, k)` | [Lookup](by-example/09-search.md) |
| `future.await?` | `future.await?` | [Mixed project](by-example/10-rust.md) |

Keep zero-based indexing and half-open ranges. Use a fresh name instead of shadowing a visible local. Named arguments such as `bill(price = 12, units = 8)` select parameters by name. At statement level `=` updates an existing binding.

For a script that prints either a number or an error message, use `println!` in both arms. Each call returns `()`. The shorter `print(x)` returns `x`.

Parenthesize both factors in `(a % 9) * (b % 9)`. The ungrouped expression multiplies by `b` before taking the last remainder. See [the overflow check](by-example/05-contracts.md#can-multiplying-two-remainders-overflow).

## Read the generated Rust

Start with [the four orders](by-example/01-scripts.md) and [the contract example](by-example/05-contracts.md).

```sh
airr build --emit=rust work/sales.airr -o work/sales.rs
airr build --release --emit=rust-module work/exact.airr -o work/exact.rs
airr build --emit=cargo work/sales.airr -o work/invoice-crate
cargo run --quiet --manifest-path work/invoice-crate/Cargo.toml
```

| Goal | Where to look |
| --- | --- |
| Follow an operation back to AirR | Find the closest `// airr line:column` comment in `sales.rs`. Keep source comments enabled for this exercise |
| See the entry check on an exported function | Open `exact.rs` and search for `ContractError` |
| Run a generated program with its dependencies | Inspect `work/invoice-crate/Cargo.toml` and `src/main.rs`. The run prints `8` and `96` |
| Distinguish machine work from proof steps | Find `.swap(` and the comparison in [the emitted sort](by-example/06-sort.md#inspect-the-executable-work) |

An emitted script may refer to crates that a standalone `rustc` command cannot find. Use `--emit=cargo` to keep those dependencies with the entry point. Choose a fresh directory for each export.
