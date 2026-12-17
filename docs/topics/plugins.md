# Can an optimizer remove every addition of zero?

After [08 · Compile time](../by-example/08-compile-time.md) and [10 · Rust projects](../by-example/10-rust.md) · [Core setup](../README.md#setup) and the [plugin crate](../../compiler/plugin/) from this checkout.

For a checked integer, `x + 0` cannot overflow or change the value. For floating-point `x = -0.0`, adding positive zero can change the sign bit. The two zeros compare equal but their reciprocals have opposite signs. Limit this pass to checked integer additions.

## Declare a pass and request it

Keep this layout so Cargo resolves the [compiler plugin](../glossary.md#plugin) API locally. The manifest schedules a specific pass after checking. Unlike a syntax transformation using `quote`, this pass sees operations after their types have been resolved.

`work/plugin/AirR.toml`

```toml
[compiler.plugins]
algebra = { package = "example-algebra", path = "./algebra" }

[compiler.pipeline]
after_check = ["algebra/fold_add_zero"]
```

`work/plugin/algebra/Cargo.toml`

```toml
[package]
name = "example-algebra"
version = "0.1.0"
edition = "2024"

[workspace]

[dependencies]
airr-plugin = { path = "../../../compiler/plugin" }

[[package.metadata.airr.passes]]
name = "fold_add_zero"
stage = "after_check"
input = "airr.func.v1"
match_ops = ["airr.add_checked"]
```

`work/plugin/algebra/src/lib.rs`

```rust
use airr_plugin::prelude::*;

pub fn register(registry: &mut Registry) -> Result<()> {
    registry.function_pass("fold_add_zero", |add| {
        (add.rhs_literal == Some(0)).then(|| add.replace_with_lhs(Rule::CheckedAddZero))
    })
}
```

The callback recognizes a zero on the right and requests a replacement by the left operand. The compiler checks the named rule. Try the pass on one eligible function and two controls.

`work/plugin/main.airr`

```rust
pub fn identity(x: i64) -> i64 { x + 0 }

pub fn keep_float(x: f64) -> f64 { x + 0.0 }

pub fn keep_nonzero(x: i64) -> i64
    requires x < 9223372036854775807
{
    x + 1
}
```

## Inspect the decision

**Trust only code you have reviewed.** Building and executing a plugin runs native Rust code, including its build dependencies. The pipeline entry selects the pass. The command-line flag grants permission to run it.

```sh
airr build --offline --emit=rust-module --trust-plugins --explain-plugins \
  work/plugin/main.airr -o work/folded.rs
airr build --offline --locked --emit=rust-module --trust-plugins --explain-plugins \
  work/plugin/main.airr -o work/folded.rs
```

Look for `accepted=true rule=CheckedAddZero`. The first build writes `work/plugin/AirR.lock`. With the same toolchain, sources and cache, the second build can reuse the compiled plugin and report `fresh=true`. The lock protects dependency resolution.

| Function in `work/folded.rs` | Expression to find | Reason |
| --- | --- | --- |
| `identity` | `x` | Checked addition with a zero literal |
| `keep_float` | `x + 0.0_f64` | Different operation |
| `keep_nonzero` | `x + 1_i64` | Literal fails the rule |

Remove `--trust-plugins` and repeat the build to get `PluginError` with `native plugins require --trust-plugins`.
