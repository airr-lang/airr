# Can the same graph handle a new batch?

After [04 · Errors](../by-example/04-errors.md) · [Core setup](../README.md#setup) for the three CPU runs. Only the last section needs a [PJRT device plugin](../glossary.md#pjrt).

## Predict the shape before allocating data

A [tensor](../glossary.md#tensor) holds a batch with two rows and three columns. Add one bias per column, then clip negative entries to zero. What output shape should you reserve?

`work/tensor.airr`

```rust
fn forward(ref a: Tensor<f32>, ref bias: Tensor<f32>) -> Tensor<f32> {
    relu(a + bias)
}

a_spec := tensor_spec(f32, 2, 3)
b_spec := tensor_spec(f32, 3)
out_spec := relu(a_spec + b_spec)
print(out_spec.shape)

a := tensor([[1, 2, 3], [-2, 0, 4]], dtype = f32)
bias := tensor([-1, 1, -3], dtype = f32)
y := forward(a, bias)
assert_eq(y.shape, out_spec.shape)
assert_eq(y.dtype, f32)
assert_eq(y.ndim, 2)
assert_eq(y.numel(), 6)
assert_eq(y.strides, c(3, 1))
print(y)
```

```sh
airr run --offline work/tensor.airr
```

The specifications give `[2, 3]`. Broadcasting aligns the trailing dimensions, so both rows use the same three offsets. The concrete result is `[[0.0, 3.0, 0.0], [0.0, 1.0, 1.0]]`. The strides tell you that advancing a row moves three elements and advancing a column moves one.

## Check a tempting rewrite

In exact arithmetic these products agree. Predict the two `f32` results before running.

`work/tensor_reassociate.airr`

```rust
a := tensor([[16777216, 1]], dtype = f32)
b := tensor([[1, -1], [1, 0]], dtype = f32)
c := tensor([[1], [1]], dtype = f32)
left := (a %*% b) %*% c
right := a %*% (b %*% c)
assert_eq(left, tensor([[0]], dtype = f32))
assert_eq(right, tensor([[1]], dtype = f32))
print(left)
print(right)
```

```sh
airr run --offline work/tensor_reassociate.airr
```

The first line is `[[0.0]]` and the second `[[1.0]]`. On the left, adding 1 to 2²⁴ rounds back to 2²⁴ before cancellation. On the right, the first row of `b` sums to zero before multiplication by the large value. A rewrite that changes grouping can change a model's answer.

## Trace once and call twice

[Trace](../glossary.md#trace) the computation to record its operations, then use [just-in-time compilation](../glossary.md#aot-and-jit) to prepare it for repeated calls.

`work/cpugraph.airr`

```rust
fn product(ref x, ref w) { x %*% w }
g := trace(product, tensor_spec(f32, 1, 2), tensor_spec(f32, 2, 1))
f := jit(g, device = "cpu")
w := tensor([[2], [3]], dtype = f32)
print(f(tensor([[1, 2]], dtype = f32), w))
print(f(tensor([[2, 2]], dtype = f32), w))
```

```sh
airr run --offline work/cpugraph.airr
```

`trace` records the operations for two shape and dtype specifications. `jit` makes a callable for the CPU. The weights and graph stay fixed. Raising the first input by one adds two to the result, from `[[8.0]]` to `[[10.0]]`. Try changing the second component by one and predict the difference.

## Optional XLA comparison

Use core for the check. To run it, follow [XLA and PJRT setup](../../BUILD.md#xla-and-pjrt). [StableHLO](../glossary.md#stablehlo) carries the tensor operations to the compiler, and the CPU plugin provides the device interface. This example compares both calls with direct evaluation.

`work/tensor_xla.airr`

```rust
fn forward(ref a: Tensor<f32>, ref b: Tensor<f32>, ref bias: Tensor<f32>) -> Tensor<f32> {
    relu(a %*% b + bias)
}

g := trace(forward, a = tensor_spec(f32, 2, 2),
                    b = tensor_spec(f32, 2, 3), bias = tensor_spec(f32, 3))
assert_eq(g.output.shape, c(2, 3))
f := jit(g, device = "cpu", backend = "xla")

a := tensor([[1, 2], [-1, 0]], dtype = f32)
b := tensor([[1, 0, -1], [0, 2, 1]], dtype = f32)
bias := tensor([-1, 1, 2], dtype = f32)
y := f(a, b, bias)
assert_eq(y, forward(a, b, bias))
print(y)

a2 := ones([2, 2], dtype = f32)
y2 := f(a2, b, bias)
assert_eq(y2, forward(a2, b, bias))
print(y2)
```

```sh
airr check --offline work/tensor_xla.airr
```

With the PJRT build and plugin ready, run `airr run --offline work/tensor_xla.airr`. The first row of the first batch should be `[0.0, 5.0, 3.0]`. With an additional CUDA PJRT plugin, repeat with `device = "cuda:0"` in the `jit` call. Keep both reference assertions in place. These small integer-valued results are exactly representable. For general floating-point inputs, decide which numerical differences your application can tolerate.

Next try [kernel tails](kernels.md) or [a sharded gradient](gradients.md).
