# Which positions can change in parallel?

After [04 · Errors](../by-example/04-errors.md) · [Core setup](../README.md#setup) for the first exercise. The optional backends below target ARM64 Linux.

## Move five particles on the CPU

Eight positions share one buffer. The last three belong to another batch. Each of the five active indices should update just one position. How can you prove to yourself that the last three positions, velocities and masses stayed intact?

`work/particles.airr`

```rust
use std::parallel

fn integrate(mut x, ref vx, dt) {
    i := parallel.index(0)
    x[i] = x[i] + vx[i] * dt
}

struct Particles {
    x: Tensor<f32>,
    vx: Tensor<f32>,
    mass: Tensor<f32>,
}

fn particles() -> Particles {
    Particles(
        x = tensor([0, 1, 2, 3, 4, -1, -2, -3], dtype = f32),
        vx = tensor([2, 2, 2, 2, 2, 2, 2, 2], dtype = f32),
        mass = tensor([1, 2, 3, 4, 5, 6, 7, 8], dtype = f32),
    )
}

initial := particles()
host := particles()
parallel.launch(integrate, mut host$x, host$vx, 0.5, dim = 5, device = "cpu")
assert_eq(host$x, tensor([1, 2, 3, 4, 5, -1, -2, -3], dtype = f32))
assert_eq(host$vx, initial$vx)
assert_eq(host$mass, initial$mass)
print(host$x)
```

```sh
airr run --offline work/particles.airr
```

Every active lane adds `2 * 0.5` to one position. `dim = 5` limits the launch to indices 0 through 4. Expect `[1.0, 2.0, 3.0, 4.0, 5.0, -1.0, -2.0, -3.0]`. Separate assertions check the read-only fields.

Replace only the left-hand `x[i]` with `x[0]`. Run `airr check --offline work/particles.airr`. Five workers would write the same location. The checker uses the [SIMT](../glossary.md#simt) indexing rule even for this CPU exercise. Expect `BackendError` with `SIMT output subscript must identify one element, warp or block`. Restore `x[i]`.

## Compare a CUDA launch

With the [CUDA build and a working device](../../BUILD.md#cuda), append this block to the restored file and rerun it. Transfer both inputs once and bring the result back for comparison.

```rust
dev_x := to_device(initial$x, "cuda:0")
dev_vx := to_device(initial$vx, "cuda:0")
parallel.launch(integrate, mut dev_x, dev_vx, 0.5, dim = 5, device = "cuda:0")
assert_eq(to_cpu(dev_x), host$x)
assert_eq(to_cpu(dev_vx), initial$vx)
```

## Keep results in order

Use the [MLIR build](../../BUILD.md#llvm-and-mlir) for this independent program. The core backend cannot emit this parallel `collect`.

`work/parallel.airr`

```rust
use std::rayon::*
xs := c(3, 1, 2, 3)
it := xs.par_iter().map(|n| n * 12)
print(it.collect())
print(it.reduce(|| 0, |a, b| a + b))
```

```sh
airr run --offline work/parallel.airr
```

Expect `[36, 12, 24, 36]` followed by `108`. The indexed iterator preserves input order on collection. Callbacks can execute in a different order, so a log inside the closure cannot reconstruct it. The reduction can group values differently. Use an associative operation with an identity, here integer addition with zero and small operands. Consider why subtraction would make a poor substitute.

Continue with [tensor shape and graph reuse](tensors.md).
