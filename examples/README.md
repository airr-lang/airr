# AirR examples

Start with the [core build](../README.md#quick-start) and put the compiler on
your [PATH](../docs/README.md#setup). Run commands from the checkout root.

```sh
airr run examples/basics/change.airr
airr run examples/basics/sales.airr
airr run examples/basics/orders.airr
```

[Change](basics/change.airr) prints `14`. [Sales](basics/sales.airr) counts only
orders for two or more units and prints `8`. [Orders](basics/orders.airr) combines
filtering, named arguments and error handling to print `8 units, total 96`.

## Read two languages side by side

Open the [full AirR tour](tour.airr) beside [Rust](tour.rs).
Line numbers match and each test teaches a language feature. The AirR file
includes proposed syntax and does not yet compile as a whole. Run the Rust
lessons with `cargo test --no-default-features --example tour`.

Compare ten [AirR proofs](proof/tour.airr) with [Lean](proof/tour.lean) line by
line. Run `airr check --offline examples/proof/tour.airr` or, with Lean installed,
`lean examples/proof/tour.lean`.

## Choose a CPU example

| Topic | What to try |
| --- | --- |
| [Basics](basics/) | Remove `ref` in [bindings](basics/bindings.airr) and compare the tuple. Change the shipping threshold in [compile-time calculations](basics/comptime.airr). |
| Errors | Compare [continuing after a bad order](basics/order-quantities.airr) with [stopping at the first error](basics/reject-quantity.airr). The second prints `2` and exits with status 1. |
| [Tables](data/) | Select the same row twice in [take-orders](data/take-orders.airr). |
| [Contracts](proof/) | Start with [an index bound](proof/proof_read.airr), then check [binary search](proof/binary_search.airr) for hits, insertion positions and duplicates. |
| Proof search on Linux | Use a [cube search](proof/cubes.airr) to [check a sum](proof/taxicab.airr), [supply witnesses](proof/cube_witnesses.airr) or [batch two searches](proof/cube_batch.airr). The [1729 demo](../docs/topics/proof-search.md) covers CPU, CUDA, retries and mapped memory. |
| [Tensors](tensor/) | Compare [inferred and computed shapes](tensor/tensor.airr), then [regroup matrix products](tensor/tensor_reassociate.airr) to see rounding change the answer. |

```sh
airr check --vc=native --vc-report examples/proof/binary_search.airr
airr run examples/proof/binary_search.airr
```

The [search walkthrough](../docs/by-example/09-search.md) shows how to break the contract.

## Projects and optional dependencies

- Run `airr run examples/rust_migration/logic/main.airr` to [call a Rust library and an AirR package](rust_migration/logic/main.airr). See the [Rust project guide](../docs/by-example/10-rust.md).
- Build the [binary trees project](binarytrees/) with `airr build examples/binarytrees`. The command prints the executable path. The project uses the Rust crate `typed-arena`.
- Run `airr run examples/data/shop-revenue.airr` to build the optional Polars adapter and [group six orders](data/shop-revenue.airr). See [data analysis](../docs/topics/data.md).
- Build the compiler in this checkout so its plugin SDK matches the local crates. Review the native Rust code in [plugins](plugins/) before running `./target/release/airr check --trust-plugins examples/plugins/main.airr`. See the [plugin guide](../docs/topics/plugins.md).

## Explore GPU kernels

The [layout simulation](gpu/gpu_layout_tv.airr) runs on the CPU. Compare
[SIMT addition](simt/simt_proof.airr) and [Tile addition](tile/tile_add.airr)
on five pairs of numbers. Both checks run without launching a kernel.

```sh
airr check examples/simt/simt_proof.airr
airr check examples/tile/tile_add.airr
```

| Directory | Where to go next |
| --- | --- |
| [simt/](simt/) | [Grid coordinates](simt/simt_grid.airr), [shared memory](simt/simt_shared.airr) and [block scans](simt/simt_block.airr) |
| [tile/](tile/) | [Indexing](tile/indexing/), [reductions and scans](tile/collectives/), [matrix products](tile/matrix/), [attention and mixture of experts](tile/nn/) |
| [gpu/](gpu/) | [Graph capture and replay](gpu/graphs/), [multiply-accumulate](gpu/mma/gpu_mma.airr) and [training and sharding](gpu/training/) |

Read [kernel tails](../docs/topics/kernels.md) and follow [backend setup](../BUILD.md)
before running CUDA or XLA examples. Files with both host and CUDA branches can
require the CUDA build even when selecting the CPU path.
