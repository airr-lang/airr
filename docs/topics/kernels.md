# What happens to an incomplete tile?

After [Tensors](tensors.md) · [Core setup](../README.md#setup) for layout simulation and all static checks. Only the device runs require [CUDA on ARM64 Linux](../../BUILD.md#cuda). Tile runs also need the cuTile writer.

This page adds five pairs of numbers two ways. With [SIMT](../glossary.md#simt) you write the work of one thread. With [Tile](../glossary.md#tile) you write the work on a block of values. In either case, what happens when the final block has spare slots?

## Count the writes on the CPU

A 3 × 5 matrix must fit into rows of stride 8. Four workers each handle two values in a 2 by 4 region. Covering the whole matrix takes four such regions. Of 32 candidate writes, how many should happen?

`work/gpu_layout_tv.airr`

```rust
use std::gpu::layout

src := layout.make(shape = (3, 5), stride = (1, 3))
dst := layout.make(shape = (3, 5), stride = (8, 1))
threads := layout.make(shape = (2, 2), stride = (2, 1))
values := layout.make(shape = (1, 2), stride = (2, 1))
tv := layout.make_tv(threads, values)
assert_eq(layout.size(tv), 8)
x := c(1, 11, 21, 2, 12, 22, 3, 13, 23, 4, 14, 24, 5, 15, 25)
out := c(-99, -99, -99, -99, -99, -99, -99, -99,
         -99, -99, -99, -99, -99, -99, -99, -99,
         -99, -99, -99, -99, -99, -99, -99, -99)
written := 0
skipped := 0
for (br in 0..2) {
    for (bc in 0..2) {
        for (lane in 0..layout.size(threads)) {
            for (slot in 0..layout.size(values)) {
                i := layout.offset(tv, (lane, slot))
                row := br * 2 + i % 2
                col := bc * 4 + i / 2
                if row < 3 && col < 5 {
                    j := layout.offset(dst, (row, col))
                    assert_eq(out[j], -99)
                    out[j] = x[layout.offset(src, (row, col))]
                    written = written + 1
                } else {
                    skipped = skipped + 1
                }
            }
        }
    }
}
assert_eq(written, 15)
assert_eq(skipped, 17)
print(out)
```

```sh
airr run --offline work/gpu_layout_tv.airr
```

Read the output in groups of eight. Each row ends in three unchanged `-99` entries. The counts distinguish 15 valid elements from 17 skipped slots. Checking the sentinel **before** each store catches a second writer even when both writers would store the same value.

## Add five numbers two ways

First give eight SIMT lanes five valid indices. The reference describes addition on active elements. Look for the guard that protects the three padding values.

`work/simt_proof.airr`

```rust
use std::gpu

fn add(ref a, ref b, mut out, n) {
    i := gpu.global_idx(0)
    if i < n { out[i] = a[i] + b[i] }
    ()
}

fn expected(x, y) { x + y }

a := tensor([4, -2, 7, 0, 11], dtype = f32)
b := tensor([1, 3, -2, 4, -5], dtype = f32)
out := tensor([-1, -1, -1, -1, -1, -1, -1, -1], dtype = f32)
gpu.launch(add, a, b, mut out, 5, grid_dim = 2, block_dim = 4, reference = expected)
print(out)
```

Now ask each tile to load four values. The last tile has only one live element. Padding supplies neutral inputs at its edge. The logical output has length five.

`work/tile_add.airr`

```rust
use std::gpu::tile

#[tile]
fn add_tiles(ref x: Tensor<f32>, ref y: Tensor<f32>, mut out: Tensor<f32>) {
    a := tile.load(x, like = out, padding = 0)
    b := tile.load(y, like = out, padding = 0)
    tile.store(mut out, a + b)
}

fn add(ref x: Tensor<f32>, ref y: Tensor<f32>) -> Tensor<f32> {
    x + y
}

x := tensor([4, -2, 7, 0, 11], dtype = f32)
y := tensor([1, 3, -2, 4, -5], dtype = f32)
z := launch(add_tiles, x, y, tile_shape = [4], device = "cuda:0", backend = "cutile")
assert_eq(z, add(x, y))
assert_eq(z, launch(add, x, y, tile_shape = [4], backend = "cutile"))
print(z)
```

Check the sources without running a kernel.

```sh
airr check --offline --vc=native --vc-report work/simt_proof.airr
airr check --offline work/tile_add.airr
```

On a configured device, run

```sh
airr run --offline work/simt_proof.airr
airr run --offline work/tile_add.airr
```

Compare the first five values with `[5, 1, 5, 4, 6]`. Only the SIMT example has three trailing `-1` entries. The Tile assertions compare an explicit kernel with ordinary addition and a second launch. A successful static check alone cannot establish those runtime results.

## Reject a missing term before timing anything

Multiply a 16 × 49 matrix of ones by a 49 × 8 matrix of ones. Add one to each result and apply ReLU. Every entry must equal 50. Omitting the last term gives 49. Both block widths below leave one term over.

`work/tune.airr`

```rust
use std::python::time
use std::gpu::tile
const K: i64 = 49
const fn plan(width: i64, tail: i64) -> i64 {
    const assert width == 8 || width == 16
    const if tail == K % width { width } else { 0 }
}
const SMALL: i64 = plan(8, 1)
const LARGE: i64 = plan(16, 1)
const MISSING: i64 = plan(16, 0)
const assert SMALL == 8 && LARGE == 16
const assert MISSING == 0

#[tile]
fn small(ref x, ref y, ref bias, mut out) {
    v := tile.matmul(x, y, bias, block = SMALL)
    tile.store(mut out, tile.where(v > 0, v, 0))
}
#[tile]
fn large(ref x, ref y, ref bias, mut out) {
    v := tile.matmul(x, y, bias, block = LARGE)
    tile.store(mut out, tile.where(v > 0, v, 0))
}

fn forward(ref a: Tensor<f32>, ref b: Tensor<f32>, ref bias: Tensor<f32>) -> Tensor<f32> {
    relu(a %*% b + bias)
}

x := ones([16, K], dtype = f32)
y := ones([K, 8], dtype = f32)
bias := ones([16, 8], dtype = f32)
expected := forward(x, y, bias)
for (step in 0..6) {
    start := time.perf_counter_ns()
    a := launch(small, x, y, bias, tile_shape = [16,8], out_shape = [16,8], k = K, device = "cuda:0")
    mid := time.perf_counter_ns()
    b := launch(large, x, y, bias, tile_shape = [16,8], out_shape = [16,8], k = K, device = "cuda:0")
    end := time.perf_counter_ns()
    assert_eq(a, expected)
    assert_eq(b, expected)
    if step > 0 { print((mid - start, end - mid)) }
}
```

```sh
airr check --offline work/tune.airr
```

`MISSING` is the result of proposing a zero-length tail. The planner returns zero to mark the proposal unusable. Change `LARGE` to `plan(16, 0)` and check again. Expect `AssertionError` with `const assertion failed`. Restore `plan(16, 1)`. This check covers the plan. The two runtime assertions separately check the implementation against the full product.

With CUDA and the Tile tools ready, run `airr run --offline work/tune.airr`. The first pair of calls warms up the two paths. Compare the five printed pairs of host elapsed nanoseconds for widths 8 and 16. Timing includes launch overhead. Repeat with the order reversed before drawing a conclusion about a particular device.
