# Where should a sharded product add bias?

After [Tensors](tensors.md) · [Core setup](../README.md#setup). Both programs run on the CPU. The last exercise needs [CUDA](../../BUILD.md#cuda).

## Split an odd dimension

A dot product has 49 terms. Split it into two [shards](../glossary.md#shard) of 24 and 25 ones. Each worker can compute part of the sum. Should each also add the bias?

The final lines use a [vector–Jacobian product](../glossary.md#jvp-and-vjp) to compute how sensitive the output is to each input in the left shard.

`work/split.airr`

```rust
use std::ops
fn product(ref x, ref w) { x %*% w }
g := trace(product, tensor_spec(f32, 1, 49), tensor_spec(f32, 49, 1))
op := ops.register("demo.product", g)
left := ops.shard_k(op, 2, 0)
right := ops.shard_k(op, 2, 1)
a := jit(left, device = "cpu")
b := jit(right, device = "cpu")
p := a(ones([1, 24], dtype = f32), ones([24, 1], dtype = f32))
q := b(ones([1, 25], dtype = f32), ones([25, 1], dtype = f32))
bias := ones([1, 1], dtype = f32)
full := jit(g, device = "cpu")
reference := full(ones([1, 49], dtype = f32), ones([49, 1], dtype = f32))
assert_eq(p + q, reference)
print(p + q + bias)
print((p + bias) + (q + bias))
dx := jit(ops.vjp(left, 0), device = "cpu")
grad := dx(ones([1, 24], dtype = f32), ones([24, 1], dtype = f32), bias)
assert_eq(grad, ones([1, 24], dtype = f32))
print(grad.shape)
```

```sh
airr run --offline work/split.airr
```

The first assertion compares the partial sum with a full-width call. The correct result is `[[50.0]]`. Adding the same bias on each worker gives `[[51.0]]`. Combine the two partial products first and apply any bias or activation to the combined result.

`ops.vjp(left, 0)` computes a vector-Jacobian product for the first input of the left shard. Here the last argument supplies the upstream derivative, a one. Each input multiplies a unit weight, so every derivative is one. Checking the values catches mistakes a shape check alone would miss. The last line prints `[1, 24]`.

## Differentiate through ReLU

What happens to the gradient where the activation clamps a negative value to zero?

`work/gradcpu.airr`

```rust
use std::ops

fn dense(ref x, ref w, ref b) { relu(x %*% w + b) }

g := trace(dense, tensor_spec(f32, 2, 4), tensor_spec(f32, 4, 2), tensor_spec(f32, 2))
op := ops.register("example.dense.v1", forward = g)
forward := jit(op, device = "cpu")
dx := jit(ops.vjp(op, input = 0), device = "cpu")
dw := jit(ops.vjp(op, input = 1, saved = true), device = "cpu")
db := jit(ops.vjp(op, input = 2, saved = true), device = "cpu")
push := jit(ops.jvp(op, input = 2), device = "cpu")

x := tensor([[1, 2, -1, 1], [2, 0, 1, -1]], dtype = f32, device = "cpu")
w := tensor([[1, 0], [0, 2], [4, -1], [1, 1]], dtype = f32, device = "cpu")
b := tensor([1, -2], dtype = f32, device = "cpu")
seed := ones([2, 2], dtype = f32, device = "cpu")
v := tensor([2, 3], dtype = f32, device = "cpu")

y := forward(x, w, b)
gx := dx(x, w, b, seed)
gw := dw(x, w, b, y, seed)
gb := db(x, w, b, y, seed)
dy := push(x, w, b, v)
print(to_cpu(y))
print(to_cpu(gx))
print(to_cpu(gw))
print(to_cpu(gb))
print(to_cpu(dy))
```

```sh
airr run --offline work/gradcpu.airr
```

| Printed value | Expected result |
| --- | --- |
| Output | `[[0, 4], [6, 0]]` |
| Gradient of the inputs | `[[0, 2, -1, 1], [1, 0, 4, 1]]` |
| Gradient of the weights | `[[2, 1], [0, 2], [1, -1], [-1, 1]]` |
| Gradient of the bias | `[1, 1]` |
| Output change along bias direction `[2, 3]` | `[[0, 3], [2, 0]]` |

The all-ones seed asks how the sum of outputs changes. Each bias affects one active output. The two calls marked `saved = true` take the saved forward value `y` before the seed. The last call uses a Jacobian-vector product to push one direction forward.

## Compare a CUDA device

In a copy of `work/gradcpu.airr`, change every `"cpu"` to `"cuda:0"`. Keep `to_cpu` for inspection. In a copy of `work/split.airr`, make the same device change and add `device = "cuda:0"` to **every** `ones` call, including the reference and the gradient assertion. Save the copies under the names below.

```sh
airr check --offline --vc=native work/backward.airr
airr check --offline --vc=native work/devsplit.airr
```

These checks can run on core. With CUDA ready, replace `check --offline --vc=native` with `run --offline`. Compare the five outputs and keep both shard assertions enabled.
