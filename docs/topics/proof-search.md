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

## Check a worker binding

`ctx.has_worker("demo")?` checks for the CPU binding without starting the
program. A binding can still fail when the first request opens the process.
The caller supplies the executable path.

After local search fails on a supported goal, a strategy can return
`ctx.fail_with_worker("no local match", "demo", "typed search", "select")`.
The original error stays visible. On native Linux an unbound worker adds
the suggested tactic and `--proof-worker demo@cpu=PATH`. Choose a trusted
executable for `PATH`. The capability is a short label and the strategy is
a name, optionally qualified with `::`. Neither field accepts commands.

`airr check --diagnostics=jsonl FILE` exposes the same hint in
`proof_worker` with `name`, `device`, `capability`, `option` and an optional
`strategy`. Catching the failure or trying a different branch discards the
hint. An explicit request with a missing binding reports the required option
directly. A bad certificate from a configured worker keeps its own error.

## Exchange binary candidates

For up to 256 signed integers, use `ctx.offload_vector(name, values)?`,
`candidate.values()?` and the Rust helper `serve_vectors`. That v1 protocol
uses one line of text per message. For other encodings, give the worker
its own CPU binding, such as `--proof-worker demo@cpu=work/demo`, and use v2.
Choose a nonzero format number together with the worker author. Change it
when the encoding changes. With `offload_bytes`, AirR sends exactly the
bytes the strategy supplies.

```rust
candidate := ctx.offload_bytes("demo", 7, c(0u8, 255u8))?
data := candidate.bytes()?
if data.len() != 1 { return ctx.fail("expected one byte") }
ctx.witness(data[0] as i64)?
```

The strategy must still prove the instantiated goal. For larger numbers,
decode into an AirR `Nat` and pass it to `ctx.witness` or `ctx.mk_nat`.
Check the number of entries and their widths before decoding.

A Rust worker can use `airr-host-std` without enabling any features.
This example proposes 3 for the request above.

```rust
use airr_host_std::proof_search::{SearchReply, serve_bytes};

fn main() -> std::io::Result<()> {
    serve_bytes(|format, data| Ok(match (format, data) {
        (7, [0, 255]) => SearchReply::Candidate(vec![3]),
        (7, _) => SearchReply::Miss,
        _ => SearchReply::Unsupported,
    }))
}
```

On Linux, the `proof-search` feature also exposes
`Session::search_bytes(format, input, max_reply_bytes, timeout, cancelled)`.
The last argument borrows an `AtomicBool`. A Rust host running the compiler
can pass an `Arc<AtomicBool>` to
`airr_native::run_with_proof_cancellation(registry, cancelled)`.
Keep it set until the call returns. The compiler checks during I/O,
at interpreter budget checks and before returning the strategy result.

### v2 wire format

Use binary stdin and stdout. Read an exact 32-byte header, then the
specified payload, for every chunk. All numbers are unsigned little-endian.
Python's `struct.Struct("<4sBBHQIIII")` describes this header.

| Byte offset | Size | Meaning |
| --- | --- | --- |
| 0 | 4 | ASCII `AIRP` |
| 4 | 1 | Version 2 |
| 5 | 1 | 0 request, 1 candidate, 2 miss, 3 unsupported format, 4 worker failure |
| 6 | 2 | Reserved, must be zero |
| 8 | 8 | Positive request ID, strictly increasing within a session |
| 16 | 4 | Format ID in `1..=4294967295` |
| 20 | 4 | Total payload bytes, at most 1,048,576 |
| 24 | 4 | Payload byte offset, starting at zero |
| 28 | 4 | Chunk bytes, exactly `min(16384, total - offset)` |

Advance the offset by the previous chunk length. All other fields except
chunk length stay fixed across a message. Send one header for an empty
message. Replies echo the request ID and format. Flush the complete reply
before waiting for the next request. Stop on EOF between messages.

Kinds 2, 3 and 4 require an empty payload. An empty candidate is still
a candidate. Kinds 2 and 3 allow another strategy branch. Neither implies
infeasibility or unboundedness. Kind 4, missing or repeated chunks, malformed
headers, truncation, cancellation and timeout abort the invocation. The
compiler may impose a tighter reply limit to fit the remaining steps and
the decoded `Vec<u8>` under `comptime.max_value_bytes`.

These hex vectors show request 1, format 7, followed by three alternative
replies. Each line is a separate message. Spaces are for readability.

```text
41495250 02000000 01000000 00000000 07000000 02000000 00000000 02000000 00ff
41495250 02010000 01000000 00000000 07000000 01000000 00000000 01000000 03
41495250 02010000 01000000 00000000 07000000 00000000 00000000 00000000
41495250 02020000 01000000 00000000 07000000 00000000 00000000 00000000
```

### Exact rational matrices

Use a matrix when a worker returns exact numbers with a common denominator.
For example, a linear proof can ask for one weight per premise. The input
has the goal in row zero and the premises in their original order.

```rust
rows := ctx.nat_linear_rows()?
width := rows[0]
count := rows[1]
data := rows[2..rows.len()].to_vec()
candidate := ctx.offload_matrix("custom", 1, data, width, 1, (count, 1))?
ctx.nat_scaled_combination(rules, candidate.scaled_values()?)
```

Here `custom` and format 1 are an agreement with the worker. The request
supplies a row-major `Vec<i64>` of numerators, the column count and a
positive `i64` denominator. The final pair specifies the required reply
shape. A different shape fails before the compiler allocates the entry
index. The proof checker recomputes the combination against the goal.

* `candidate.entry(row, column)?` returns `(negative, magnitude, denominator)`
  with types `(bool, Nat, Nat)`. Indices start at zero.
* `candidate.scaled_values()?` returns the denominator followed by row-major
  numerators. It fails if any value is outside the signed 64-bit range.
  Weights 1/2 and 1 with denominator 2 give `c(2, 1, 2)`.

The v2 payload starts with two little-endian `u32` counts, rows then columns.
Columns must be in `1..=65536` and the product must be at most 65,536.
Next come the positive denominator and exactly one signed numerator per
entry. A scalar uses shape `(1, 1)`. An empty column uses `(0, 1)`.

Each integer starts with a little-endian signed `i16` byte count. Its sign
is the sign of the integer. Read the absolute count of magnitude bytes,
least significant first, with a maximum of 512 bytes (4,096 bits).
Zero has count zero. A nonempty magnitude must end in a nonzero byte.
Keep the common denominator as supplied. No trailing bytes are allowed.

For example, the following payload represents two rows `[1/2, -3/2]`
and `[0, 256/2]`.

```text
02000000 02000000 0100 02 0100 01 ffff 03 0000 0200 0001
```

In Rust, `ExactMatrix::from_bytes` decodes a request.
Use `ExactMatrix::from_i64` or `ExactMatrix::from_parts` with
`SignedMagnitude` to build a reply, then call `into_bytes()`.
`serve_vectors_and_bytes` accepts v1 and v2 on one connection with one
increasing request ID sequence.

For incremental decoding, pass a closure such as
`|reader| ExactMatrix::read(reader, Some((2, 1)))` to
`Session::search_decoded` after the usual `search_bytes` arguments.
`CandidateReader::read_exact` handles fields spanning chunks.
The decoder must consume the entire payload. Keep partial results local
until the session returns successfully.

### Sparse polynomials

`ctx.offload_sparse(name, format, rules)?` uses the normalization lemmas
accepted by `ctx.normalize_nat`. The goal comes first, followed by Nat
inequalities in context order. Each row represents right minus left, with
one more unit subtracted for a strict bound. Zero polynomials keep their
slots. The response is an exact matrix with one row per premise and one
column. Check the weights against the original goal before closing it.

Rust workers use `SparsePolynomials::from_bytes`. The payload starts with
little-endian `u32` counts for variables and rows. Each row starts with a
`u32` term count. A term contains a nonzero `i64` coefficient, a `u32` degree
and that many `u32` indices into the Nat locals in declaration order. All
indices start at zero. Factors are sorted, so `[0, 0, 2]` represents
`x₀² x₂`. Constants have no factors. Factor lists within a row must be
strictly increasing in lexicographic order.

The codec allows 65,536 variables, 1 to 1,024 rows, 16,384 terms,
65,536 factors total and degree up to 64. The current Nat extractor uses
the sum-of-squares normalizer and supports degree up to four.

### Typed application search

Give the worker a list of allowed terms. Here the strategy offers a rule
and two locals of the same type. The worker must select the right local.

```rust
const fn select(mut ctx: ProofContext, terms: Vec<Expr>) -> Result<Null, ProofError> {
    candidate := ctx.offload_expr("demo", 9, terms)?
    ctx.close_main_goal(candidate.expr()?)
}

pub proof fn point(P: fn(Nat) -> Prop, x: Nat, y: Nat)
    requires h: forall |n: Nat| P(n)
    ensures P(y)
by { select(h, x, y) }
```

This Rust worker tries the first rule on the final argument of the target.
Bind it with `--proof-worker demo@cpu=PATH`.

```rust
use airr_host_std::proof_search::{Application, Pattern, SearchReply, TypedGoal, serve_bytes};

fn main() -> std::io::Result<()> {
    serve_bytes(|format, data| {
        if format != 9 {
            return Ok(SearchReply::Unsupported);
        }
        let query = TypedGoal::from_bytes(data)?;
        let Pattern::Apply(_, arg) = &query.target else {
            return Ok(SearchReply::Miss);
        };
        let Some(i) = query.inputs.iter().position(|x| &x.term == arg.as_ref()) else {
            return Ok(SearchReply::Miss);
        };
        let proof = Application::Apply(
            Box::new(Application::Input(0)),
            Box::new(Application::Input(i as u32)),
        );
        Ok(SearchReply::Candidate(proof.to_bytes(query.inputs.len())?))
    })
}
```

AirR reconstructs each application from the original expressions, checks
argument types, and compares the resulting type with the current goal
without assigning any metavariables. A type mismatch permits a retry.
A malformed reply or an unknown input index terminates the invocation.
Closing the goal still requires a proof checked by the kernel.

For other languages, the request starts with two little-endian `u32`
counts for local declarations and inputs. It contains the target pattern,
then each input's term and type patterns. Each pattern starts with a
one-byte tag. Tags 0, 1 and 2 have a `u32` index for an opaque symbol, a
local declaration or a bound variable respectively. Declaration indices
start at zero. Bound index zero refers to the innermost binder. Constants
with their universe arguments, sorts and literals receive request-local
symbol IDs. Tags 3 through 6 encode application, universal quantification,
existential quantification and lambda. Each is followed by two patterns.
Only the second pattern of a binder sees its new variable.

The reply uses its own two tags. Byte 0 followed by a little-endian `u32`
selects an offered input. Byte 1 is followed by the function and argument
in the same prefix encoding. For `h(y)`, return `01 00 00000000 00 02000000`.
The request allows 1 to 256 inputs, 65,536 locals, 4,096 nodes and 64
levels of nesting. The reply allows 127 nodes and 32 levels. No trailing
bytes are allowed.
