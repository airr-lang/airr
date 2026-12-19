# Prove inequalities with an optimization worker

How large can `3x + 4y` be on the unit disk in the first quadrant?
The worker finds a candidate maximum of **5** at **(3/5, 4/5)**.
AirR checks that the point attains 5 and that every allowed point satisfies
the bound. A numerical estimate alone cannot close either goal.

## Choose an open-source solver

Start with **Clarabel** for the three examples below. It runs them all
with the default build. For repeated searches, pick a solver by the
certificate you need.

| What you want to prove | Try first | Why |
| --- | --- | --- |
| A linear inequality from weighted premises, as in [linear.airr](examples/linear.airr) | **feasible** | Fastest search for weights on the six linear problems below. |
| An optimum for a linear program (LP), a quadratic invariant, or a bound with integer branches | **Symplex** | Fastest on these batches. It computes rational points and multipliers directly. The worker handles integer branching. |
| A sum of squares using diagonal dominance, as in [sos.airr](examples/sos.airr) | **feasible** | Fastest when premises leave the cross terms unchanged. |
| A sum of squares where polynomial constraints change cross terms such as `xy` | **Symplex** | Fastest on the ten constrained problems. |
| A [disk bound](examples/disk.airr) or another second-order cone problem | **Clarabel** | Supports second-order cones and scaled diagonal dominance. |
| A positive semidefinite matrix or a general Gram matrix decomposition | **Clarabel** with `clarabel-sdp` | Adds semidefinite cones and requires system OpenBLAS. Select `clarabel` at runtime. |

If an LP finds no sum-of-squares certificate, try Clarabel. It can also
search with second-order cones. The last two recommendations reflect cone
support. The [timings](#performance-on-small-problems) cover problems all
three solvers can search. AirR checks the resulting certificates in every case.

## Build on Linux

Run these commands from the repository root. The worker has its own Cargo
workspace and lockfile. The [core compiler](../README.md#quick-start)
builds independently of the solvers.

```sh
cargo build --locked --release --no-default-features --features core --bin airr
cargo build --locked --release --manifest-path proof-optimization/Cargo.toml
airr="$PWD/target/release/airr"
worker="$PWD/proof-optimization/target/release/proof-optimization"
"$worker" --disk 3 4 "$airr"
```

Look for `verified maximum 5`. The default solver is Clarabel. The examples
run on the CPU without Lean, a GPU or a system BLAS installation.

To try all three LP solvers in one build, keep the default features and
select a solver for each command with `AIRR_PROOF_SOLVER`.

```sh
cargo build --locked --release --manifest-path proof-optimization/Cargo.toml --features feasible,symplex
AIRR_PROOF_SOLVER=feasible "$airr" --server=off check --offline \
  --proof-worker "linarith@cpu=$worker" proof-optimization/examples/linear.airr
AIRR_PROOF_SOLVER=symplex "$worker" --program lp i 1 le 7 2 "$airr"
```

For semidefinite problems, install system OpenBLAS and add `clarabel-sdp`
to the Cargo feature list. Leave the solver set to `clarabel` for cone problems.

## Check the three examples

Only bind a [worker](../docs/topics/proof-search.md) you trust. It runs with
your permissions. Each example uses the [strict axiom policy](examples/AirR.toml).

1. In [linear inequalities](examples/linear.airr), prove the same result twice.
   The first proof supplies weights 1/2 and 1 as `linarith_cert(2, 1, 2)`.
   The second asks `linarith_lp()` to find them.
2. In [sums of squares](examples/sos.airr), start with
   `2xy ≤ x² + y²`. The gap is `(x − y)²`. The last proof adds a constraint.
3. [The disk maximum](examples/disk.airr) uses a custom tactic to request
   a bound and a point. It represents the point as `(a/s, b/s)` with
   `s > 0`. The final `sos(r, pos)` proves the bound for any admissible
   rational point `(x/r, y/r)`.

```sh
"$airr" --server=off check --offline --proof-worker "linarith@cpu=$worker" proof-optimization/examples/linear.airr
"$airr" --server=off check --offline --proof-worker "sos@cpu=$worker" proof-optimization/examples/sos.airr
"$airr" --server=off check --offline --proof-worker "sos@cpu=$worker" proof-optimization/examples/disk.airr
```

Add `--proof-report` to see the policy and the axioms used for each goal.
Try changing `3*a + 4*b == m*s` to `3*a + 4*b == (m+1)*s`. The suggested
point still lies on the disk, but the equality fails.

## Solve a linear program directly

Maximize `x` over the rationals subject to `2x ≤ 7`. The shape `r` declares
one rational variable. Its objective coefficient is 1. Each constraint
lists the relation, the right side and the coefficients, in that order.

```sh
"$worker" --program lp r 1 le 7 2 "$airr"
"$worker" --program lp i 1 le 7 2 "$airr"
```

The first maximum is **7/2**. Changing `r` to `i` restricts the variable
to integers, so the maximum falls to **3**. Use `--emit-program` in place
of `--program` to read the checked AirR source.

## Exact linear programming with Symplex

Build the optional Symplex backend to search over rational numbers. The
worker uses one denominator for the primal and dual solutions. It reports a
miss if the denominator or any nonnegative numerator exceeds 4096.

```sh
cargo build --locked --release --manifest-path proof-optimization/Cargo.toml \
  --no-default-features --features symplex
"$airr" --server=off check --offline --proof-worker "linarith@cpu=$worker" proof-optimization/examples/linear.airr
"$worker" --optimal 2 1 4 1 2 4 2 3 "$airr"
```

The last command checks a maximum of **20/3** at **(4/3, 4/3)** using
dual weights **(1/3, 4/3)**. AirR checks both points and the matching values.

To search for weights on native verification conditions, bind the worker
as `vc_lp@cpu`. Try it on [binary search](../examples/proof/binary_search.airr).

```sh
out=$(mktemp -d)
"$airr" --server=off check --offline --vc=native --vc-report \
  --proof-worker "vc_lp@cpu=$worker" --emit-vc "$out/search.json" examples/proof/binary_search.airr
"$airr" --server=off check --offline --vc=native --vc-report \
  --replay-vc "$out/search.json" examples/proof/binary_search.airr
```

The first check reports `checked_lp_branches`. AirR verifies that all
variables cancel and the weighted constant is positive. Oversized requests
and misses fall back to native elimination. Invalid weights and timeouts
fail the check. Replay needs no worker.

## Performance on small problems

Each time is the **median in microseconds per batch**. Compare values
within a row. ★ marks the shortest time. The first three rows measure
model construction and solving. The other rows also include certificate
recovery. Integer programs include all branches and infeasible leaves.

| Workload | Problems | Clarabel | feasible | Symplex |
| --- | ---: | ---: | ---: | ---: |
| Linear inequality weights | 6 | 81.2 | ★ **29.2** | 57.3 |
| Quadratic invariants | 4 | 80.1 | 60.6 | ★ **42.0** |
| Two-variable LP with primal and dual solutions | 5 | 55.2 | 30.2 | ★ **21.6** |
| LP with signed variables | 3 | 68.8 | 51.9 | ★ **40.7** |
| Mixed-integer LP | 4 | 343.9 | 206.3 | ★ **127.9** |
| Diagonally dominant sums of squares (DSOS) | 4 | 54.7 | ★ **20.4** | 26.6 |
| DSOS with constraints that can change cross terms | 10 | 281.2 | 194.8 | ★ **161.6** |

We used Clarabel 0.11.1, feasible 0.5.4 and Symplex 0.60.1 on one
Arm Cortex-X925 core under Linux in a release build. Each of three runs warmed up the
solvers, rotated their order and timed 100 batches. The table shows the
median of the three run medians. The results describe these small inputs.
For larger or sparser models, measure your own workload.

**For a single proof, start with the default.** We also checked the six
linear goals in 20 fresh AirR processes per solver, including startup,
library loading, proof construction and kernel checks. Each solver passed
120 of 120 goals. Median time for the whole batch ranged from 1.340 to
1.342 seconds. Switching LP solvers made little difference to that wait.
