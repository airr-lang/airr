# Find a second way to make 1729

You know that **1³ + 12³ = 1729**. Can a search program find a different pair?
Give it just the number 1729. The worker proposes a [witness](../glossary.md#witness).
AirR builds a proof from the answer and checks it on the CPU. You can try the whole exercise on Linux
with the [core build](../../README.md#quick-start). Lean and a GPU are optional.

Run the commands from the checkout root with [`airr` on your PATH](../README.md#setup).
Use only programs you trust. A worker runs with your permissions. AirR
checks the mathematics of the answer but does not sandbox the executable.

## Ask twice in one process

The [worker](../../examples/proof/cubes.airr) searches
`1 ≤ x ≤ y ≤ 128` and returns `1000 * x + y`. It keeps the largest matching
`x`, so for 1729 it will walk past the pair you already know.

```sh
mkdir -p work
airr build --offline --release --emit=proof-worker --entry solve \
  examples/proof/cubes.airr -o work/cubes-cpu
printf '1 1729\n2 91\n3 13\n' | work/cubes-cpu
```

```text
1 1729 9010
2 91 3004
3 13 0
```

Each reply echoes the increasing request number and the input, then gives
one signed integer. Decode `9010` as **9³ + 10³ = 729 + 1000 = 1729**.
The next pair gives **3³ + 4³ = 91**. Zero means the search found no pair
in its range. That answer proves nothing about larger inputs.

## Check the answer against the original goal

The [strategy](../../examples/proof/taxicab.airr) reads the literal on
the right side of the equation. Its only request is

```rust
code := goal.offload("cubes", total, device = "auto")?
```

The strategy splits the answer into two natural numbers, constructs the
two cubes with `mk_nat_mul`, then adds them with `mk_nat_add`. It returns
`Eq::refl` applied to that sum. For the first goal the CPU kernel has to
reduce **9³ + 10³** to the same value as **both** sides of **1³ + 12³ = 1729**.
The exported theorem states that equality. Its proof records the second
pair. It makes no claim about how many other pairs exist.

```sh
airr check --offline --proof-report --proof-worker cubes@cpu=work/cubes-cpu \
  examples/proof/taxicab.airr
airr build --offline --emit=proof-ir --entry taxicab \
  --proof-worker cubes@cpu=work/cubes-cpu examples/proof/taxicab.airr \
  -o work/taxicab.ndjson
```

Look for `"status":"checked"` and `"used":[]` for both `taxicab` and `another`.
Within one command the two goals share a worker. Each new command starts
fresh. You can now check the saved proof without the worker or CUDA.
Use the same library checker as the compiler.

```sh
cargo run --locked --offline -p airr-proof-ir -- \
  --check --proof-library work/taxicab.ndjson taxicab
```

Expect `taxicab checked` and `no axioms`.

## Try a plausible wrong answer

Save this file as `work/wrong.airr`. It answers every request with 9 and 11.

```rust
pub fn solve(total: i64) -> i64 { 9011 }
```

```sh
airr build --offline --emit=proof-worker --entry solve work/wrong.airr -o work/wrong
airr check --offline --proof-worker cubes@cpu=work/wrong examples/proof/taxicab.airr
```

The last command should fail with `taxicab: type mismatch`. The two numbers
fit the bounds, but 9³ + 11³ is 2060. The worker cannot mark a goal solved.

## Prove that the pairs exist

What if the theorem itself asks for two numbers? The
[writable strategy](../../examples/proof/cube_witnesses.airr) proves that
**1729 and 91 each have a representation as a sum of two cubes**.
`apply(And::intro)` splits the claim into two goals.

```rust
pub proof fn two_pairs()
    ensures (exists |x: Nat, y: Nat| x*x*x + y*y*y == 1729) &&
            (exists |a: Nat, b: Nat| a*a*a + b*b*b == 91)
by {
    apply(And::intro)
    find_cubes(1729)
    find_cubes(91)
}
```

In the first call, `ctx.nat_value(total)?` reads the literal argument 1729.
`ctx.offload("cubes", n)?` returns a candidate for the current goal.
Read `candidate.value()?` before changing goals. It gives the integer 9010.
The strategy decodes it and calls `ctx.witness(9)?` and `ctx.witness(10)?`.
Each call [supplies a witness](../proofs/03-quantifiers.md#give-a-witness)
and leaves its condition to prove. The remaining goal is
**9³ + 10³ = 1729**. The CPU checks reflexivity after reduction.
The second call does the same for 3 and 4.

```sh
airr build --offline --emit=proof-ir --entry two_pairs --proof-report \
  --proof-worker cubes@cpu=work/cubes-cpu examples/proof/cube_witnesses.airr \
  -o work/two-pairs.ndjson
cargo run --locked --offline -p airr-proof-ir -- \
  --check --proof-library work/two-pairs.ndjson two_pairs
```

Expect `two_pairs checked, 12 dependencies, no axioms`. The saved proof
contains the witnesses and can be checked without a worker.

To see rollback, copy the example to `work/retry.airr`. Replace the first
`find_cubes(1729)` with `find_cubes(91)` and run the command below.
The first goal still asks for 1729, so 3 and 4 fail with
`Eq::refl does not match the goal`.

```sh
airr check --offline --proof-worker cubes@cpu=work/cubes-cpu work/retry.airr
```

Now put `try(find_cubes(91))` followed by `find_cubes(1729)` in that spot.
Run the check again. The failed attempt rolls back both witness choices
and discards its candidate. The next request gets a fresh number and
the proof succeeds.

## Search for both pairs in one request

The [batch strategy](../../examples/proof/cube_batch.airr) sends one
request while the conjunction is still the current goal. It reads the
reply, applies `And::intro`, then proves each equality separately.
An incorrect second answer makes the whole attempt fail.

The [worker entry `solve_two`](../../examples/proof/cubes.airr) uses two
seven-digit fields. Each total fits because **2 × 128³ = 4,194,304**.
The request `17290000091` represents 1729 and 91. Its reply
`90100003004` represents 9010 and 3004. This encoding is specific to
the example. The worker protocol still sends one integer each way.

```sh
airr build --offline --release --emit=proof-worker --entry solve_two \
  examples/proof/cubes.airr -o work/cubes2-cpu
printf '1 17290000091\n' | work/cubes2-cpu
airr build --offline --emit=proof-ir --entry two_pairs \
  --proof-worker cubes2@cpu=work/cubes2-cpu examples/proof/cube_batch.airr \
  -o work/batch.ndjson
cmp work/two-pairs.ndjson work/batch.ndjson
```

## Run the same strategy on CUDA

Use the [CUDA build and runtime tools](../../BUILD.md) on ARM64 Linux.
The CUDA branch launches one block per `x` and one thread per `y`.
Only one `y` can match in each block. The host chooses the last nonzero
block result. This tiny example illustrates the handoff. GPU startup
costs more than the search here.

```sh
airr build --offline --release --cfg cuda --emit=proof-worker --entry solve \
  examples/proof/cubes.airr -o work/cubes-gpu
AIRR_CUDA_TRACE=1 airr build --offline --emit=proof-ir --entry taxicab \
  --proof-worker cubes@cuda:0=work/cubes-gpu examples/proof/taxicab.airr \
  -o work/taxicab-gpu.ndjson
cmp work/taxicab.ndjson work/taxicab-gpu.ndjson
AIRR_CUDA_TRACE=1 airr build --offline --emit=proof-ir --entry two_pairs \
  --proof-worker cubes@cuda:0=work/cubes-gpu examples/proof/cube_witnesses.airr \
  -o work/two-pairs-gpu.ndjson
cmp work/two-pairs.ndjson work/two-pairs-gpu.ndjson
```

Look for two submissions sharing one CUDA context in each build.
With the same compiler revision, both comparisons should finish silently.
By default each request copies 1,024 bytes of results and an 8-byte
overflow flag in each direction.

## Try mapped memory on GB10

Build the two-input worker and compare the two memory settings.
Each run uses one grid of 256 blocks and waits once. The first 128
blocks search for the first pair and the remaining blocks search for
the second pair.

```sh
airr build --offline --release --cfg cuda --emit=proof-worker --entry solve_two \
  examples/proof/cubes.airr -o work/cubes2-gpu
for mode in copy mapped; do
  AIRR_CUDA_I64_MEMORY="$mode" AIRR_CUDA_POOL_BYTES=1048576 AIRR_CUDA_TRACE=1 \
    airr build --offline --emit=proof-ir --entry two_pairs \
      --proof-worker cubes2@cuda:0=work/cubes2-gpu examples/proof/cube_batch.airr \
      -o "work/batch-$mode.ndjson"
  cmp work/batch.ndjson "work/batch-$mode.ndjson"
done
```

In `copy` mode look for `HtoD` and `DtoH` of 2,048 and 8 bytes each.
In `mapped` mode, the CPU and GPU share pinned storage for these `i64`
buffers. Look for `mapped_write`, one `airr_simt`, one `host_wait`, then
`mapped_read`. The host still copies values into and out of its own
arrays. The CUDA transfers disappear.

The pool limit covers idle device and mapped buffers together. It
defaults to zero. Run the two-request example with the same settings to
see `mapped_reuse` on its second request. A new process starts with an
empty pool. Mapping can slow some kernels, so measure with your workload.

## Use your own worker

* Compile an `i64 -> i64` function with `--emit=proof-worker`. Reserve
  standard output for the protocol. Bind the executable on the command
  line with `--proof-worker NAME@DEVICE=PATH`. The name in a strategy
  only looks up this binding.
* The default `"auto"` looks for `cpu` first, then `cuda:0`.
  Without a binding, `goal.offload` returns `None` and `ctx.offload`
  returns a recoverable `ProofError`.
  An explicit device requires its own binding. Device labels select
  executables. The worker code determines where the computation runs.
* `goal.offload` returns `Option<i64>`. A writable `ProofContext` uses
  `ctx.offload`, which returns `Result<ProofCandidate, ProofError>`.
  The handle expires if you restore a snapshot taken before the request.
  Reading it under another goal fails even if the two statements match.
  The decoded integer is ordinary data. Only a proof can close the goal.
* The checker sends one request at a time. A mismatched reply, a broken
  connection or a timeout stops the attempt. The wait shares the
  strategy's `comptime.timeout` budget, 30 seconds by default.
  Keep the original goal and all proof handles in the strategy.
