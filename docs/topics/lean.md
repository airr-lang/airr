# How can I use Lean proofs in AirR?

To write your first proof entirely in AirR, start with [implications and negations](../proofs/01-implications.md).

Already have a [Lean](../glossary.md#lean) theorem? [Import it into a proof](#import-a-theorem-from-lean). Starting with an AirR contract? [Send one obligation to Lean](#send-one-obligation-to-lean). To turn a supported Lean definition into executable AirR code, see [Euclid's algorithm](#extract-euclids-algorithm).

## Import a theorem from Lean

Use a [single file](#start-with-one-file) for a self-contained proof. If it imports another project module or Mathlib, [point AirR at your Lake project](#use-an-existing-lake-project).

### Start with one file

In [the stable sort](../by-example/06-sort.md), the earlier order wins a price tie. Suppose you already wrote that rule in Lean. Give each order a numeric ID and pass the earlier ID first.

Use the [core setup](../README.md#setup) and [Lean toolchain](../../BUILD.md#lean). Run the commands from your own AirR project. Only import sources you trust, since Lean and Lake can execute code during a build.

`work/Tie.lean`

```lean
namespace Orders

def winner (earlier _later : Nat) : Nat := earlier

theorem winner_eq (earlier later : Nat) :
    winner earlier later = earlier := rfl

end Orders
```

`work/tie.airr`

```rust
library(rules, path = "./Tie.lean")
use rules::Orders

proof fn earlier_wins(a: Nat, b: Nat)
    ensures Orders::winner(a, b) == a
{
    Orders::winner_eq(a, b)
}
```

```sh
airr check work/tie.airr
```

Expect the check to pass. Change `== a` to `== b` and check again. The theorem proves that the first ID wins, so AirR should reject the new claim. Restore `== a`.

To use your own file, change the path relative to the script. You choose the alias `rules`. Append the public Lean name, replacing each `.` with `::`. For example, `Orders.winner_eq` becomes `rules::Orders::winner_eq`. Importing the namespace with `use rules::Orders` lets you write `Orders::winner_eq` in the proof.

`airr check` exports just the declarations your proof uses and their dependencies. AirR caches the export, refreshes it after edits and checks the proof on each run. You can use imported definitions in proofs. For executable code, see [program extraction](#extract-euclids-algorithm).

### Share the import across a project

Move the source location into your project's manifest. Copy `work/tie.airr` to `work/desk/src/main.airr` and remove just the `library(...)` line. Keep `use rules::Orders` and the proof.

`work/desk/AirR.toml`

```toml
[dependencies]
rules = { path = "../Tie.lean" }
```

```sh
airr check work/desk/src/main.airr
```

### Use an existing Lake project

Suppose the same declarations live in `Desk/Tie.lean` inside a Lake project at `work/lean`. Replace the `rules` line in `work/desk/AirR.toml` with

```toml
rules = { lake = "../lean", module = "Desk.Tie" }
```

Run the same check. The path is relative to `AirR.toml`. Choose the module that defines the public theorem or definition you want. The theorem still belongs to the `Orders` namespace, so the AirR proof stays the same.

Lake builds the selected module and its dependencies. Your Lean project controls their versions. Use `airr check --offline` once the dependencies are available locally. Declare source imports directly in the root AirR project. Editor checks and transitive AirR dependencies cannot start Lean builds.

### Use Mathlib from your Lake project

If `work/lean` already depends on Mathlib, select the module that provides `Function.eval_apply`. You can use the same approach for any library in that project.

`work/logic/AirR.toml`

```toml
[dependencies]
mathlib = { lake = "../lean", module = "Mathlib.Logic.Function.Basic" }
```

`work/logic/src/main.airr`

```rust
use mathlib::Function

proof fn eval_nat(n: Nat, f: fn(Nat) -> Nat)
    ensures Function::eval(n, f) == f(n)
{
    Function::eval_apply(n, f)
}
```

```sh
airr check --proof-report work/logic/src/main.airr
```

Look for `"used":[]`. This proof needs no axioms. If another theorem needs a forbidden axiom, [check its dependency chain](#use-an-offline-mathlib-package) before enabling `--proof-axioms=lean-compatible`.

### Adjust proof limits

AirR checks imported proofs with a default dependency depth of **256**. On Linux, it uses the smaller of physical RAM and any cgroup v2 memory limits to choose a workspace limit once per compiler process.

| Effective memory | Default proof workspace |
| --- | ---: |
| Below 32 GiB or unknown | 2 GiB |
| 32 GiB to below 64 GiB | 3 GiB |
| 64 GiB to below 128 GiB | 4 GiB |
| 128 GiB or more | 8 GiB |

Use `--proof-report` to see the selected limit. If you see `library arena bytes limit exceeded`, try a larger workspace for one run.

```sh
airr check --proof-depth 256 --proof-memory 12GiB --proof-report work/logic/src/main.airr
```

Look for `"depth":256` and `"arena_bytes":12884901888` in the `proof-budget` line. To keep these settings, add the following section to the **root** `work/logic/AirR.toml`.

```toml
[proof]
depth = 256
memory = "12GiB"
```

- `depth` accepts 1 through 256. Each theorem alias adds one level. A depth error at 256 means the chain exceeds the supported limit.
- `memory` accepts a positive whole number of bytes or a size with `B`, `KiB`, `MiB` or `GiB`. AirR allocates the workspace as needed. Lean, Lake and the compiler use additional memory.
- `airr check` and `airr build` read the same settings. Each command-line option overrides its project setting for that run. Cached exports are checked again with the current limits.

The default axiom policy stays strict. If you choose to allow `propext`, `Classical.choice` and `Quot.sound`, add `axioms = "lean-compatible"` under the same `[proof]` heading. Resource limits never grant permission to use axioms.

## Send one obligation to Lean

Start with the [core setup](../README.md#setup). You can read element `i` when it is below the active length `n` and that length fits in the vector. [Chapter 09](../by-example/09-search.md#reuse-a-bound) proves the inequality in AirR. This time select the first indexing operation of `read_a`.

`work/proof_read.airr`

```rust
pub fn read_a(ref a: Vec<i64>, i: i64, n: i64) -> ref i64
    requires 0 <= i && i < n
    requires n <= a.len()
{
    a[i]
}
```

```sh
airr check --offline --vc=native --emit-lean read_a:0 work/Read.lean work/proof_read.airr
```

Expect `pending`. Open `work/Read.lean`. Keep the generated metadata comment and the theorem signature intact. Replace only `sorry` with the proof below, retaining indentation.

```lean
  exact Nat.lt_of_lt_of_le active ha
```

`active` states `i < n`. The premise `ha` states `n ≤ lenA`. Lean composes these to obtain `i < lenA`. AirR checks the translation from signed indices, nonnegativity and the premises. A proof of the natural-number inequality alone would miss those obligations.

Use a Lean file you trust. With the [pinned toolchain](../../BUILD.md#lean) installed, run

```sh
airr check --offline --use-lean read_a:0 work/Read.lean --emit-vc work/read.json \
  --proof-report --vc-report work/proof_read.airr
airr check --offline --vc-report --replay-vc work/read.json work/proof_read.airr
```

Look for `"status":"checked"` and `"used":[]` on the first run and `theorem=core replayed=true` on the second. If you edit the read, regenerate the goal before using the proof again. See [replay after a contract change](replay.md).

## Use an offline Mathlib package

**Optional input required.** The checkout includes a [source lock](../../proof-libs/source.lock) and [symbol inventory](../../proof-libs/public/Mathlib.json). The compiled package is separate. If you have it, place the whole directory at `work/mathlib`. It must export `Function.eval`, `Function.eval_apply` and, for the last exercise, `Function.LeftInverse.comp_eq_id`. You can [skip to extraction](#extract-euclids-algorithm) if you only have Lean.

Keep the [same `work/logic/src/main.airr`](#use-mathlib-from-your-lake-project). To check it without installing Lean, point `work/logic/AirR.toml` at the prepared package.

```toml
[dependencies]
mathlib = { path = "../mathlib" }
```

`work/logic/src/again.airr`

```rust
use mathlib::Function
use std::proof::rfl
proof fn eval_apply<A: Sort(_), B: fn(A) -> Sort(_)>(
    x: A,
    f: fn(a: A) -> B(a),
)
    ensures Function::eval(x, f) == f(x)
by { rfl() }
```

```sh
airr build work/logic/src/main.airr --offline --emit=proof-ir --entry eval_nat \
  --proof-report -o work/eval.ndjson
airr build work/logic/src/again.airr --offline --emit=proof-ir --entry eval_apply \
  --proof-report -o work/again.ndjson
```

The first proof applies a library theorem at `Nat`. The second uses the definition of evaluation and reflexivity, allowing the result type to depend on the input. Check that the strict reports have empty `direct` and `used` lists.

To see a transitive dependency on an axiom, use a different theorem.

`work/logic/src/cited.airr`

```rust
use mathlib::Function::LeftInverse::comp_eq_id as cited
```

```sh
airr build work/logic/src/cited.airr --offline --emit=proof-ir --proof-library \
  --entry cited --proof-report --proof-axioms=lean-compatible -o work/cited.ndjson
```

The report traces `cited → Function.LeftInverse.comp_eq_id → funext → Quot.sound`. Rerun with `--proof-axioms=airr-strict`. Expect `ProofError` and `axiom forbidden`. Previously accepted output does not grant permission to use an axiom on a later check.

## Extract Euclid's algorithm

Start with the invariant behind the Euclidean algorithm. If `m` is positive, replacing `(m, n)` with `(n % m, m)` preserves the gcd and reduces the first number. What connects the eventual output to Lean's `Nat.gcd`?

`work/Euclid.lean`

```lean
namespace Euclid

/-- Finite executions of the AirR loop with state (m,n). -/
inductive Runs : Nat → Nat → Nat → Prop where
  | done (n : Nat) : Runs 0 n n
  | step {m n r : Nat} (h : m ≠ 0) : Runs (n % m) m r → Runs m n r

private theorem bounded (fuel m n r : Nat) (lt : m < fuel) :
    Runs m n r ↔ r = Nat.gcd m n := by
  induction fuel generalizing m n with
  | zero => exact False.elim (Nat.not_lt_zero m lt)
  | succ fuel ih =>
    rw [Nat.gcd_def]
    cases m with
    | zero =>
      rw [ite_eq_left rfl]
      constructor
      · intro run
        cases run with
        | done => rfl
        | step ne _ => exact False.elim (ne rfl)
      · intro eq
        subst r
        exact Runs.done n
    | succ k =>
      have h := Nat.succ_ne_zero k
      rw [ite_eq_right h, ← ih (n % k.succ) k.succ
        (Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.succ_pos k)) (Nat.le_of_lt_succ lt))]
      constructor
      · intro run
        cases run with
        | step _ rest => exact rest
      · exact Runs.step h

theorem correct (m n r : Nat) : Runs m n r ↔ r = Nat.gcd m n :=
  bounded m.succ m n r (Nat.lt_succ_self m)

theorem terminates (m n : Nat) : Runs m n (Nat.gcd m n) :=
  (bounded m.succ m n _ (Nat.lt_succ_self m)).mpr rfl

end Euclid
```

`Runs` describes finite executions. The induction bounds the first argument by a decreasing fuel value. `correct` states exactly which result an execution can have. `terminates` supplies such an execution.

Put the pinned `lean` and `leanexport` executables on `PATH`. If you set `AIRR_LEAN_BIN` during setup, use `export PATH="$AIRR_LEAN_BIN:$PATH"`. Run the following from the checkout root. The subshell keeps the module path local to the export.

```sh
(
  set -e
  cd work
  export LEAN_PATH="$PWD"
  lean -DwarningAsError=true -o Euclid.olean Euclid.lean
  leanexport Euclid -- Nat.gcd_def Nat.mod_lt Euclid.correct Euclid.terminates > defs.ndjson
)
airr extract --offline --entry Nat.gcd work/defs.ndjson \
  --proof-axioms=lean-compatible --equation Nat.gcd_def \
  --equivalence Euclid.correct --check-theorem Euclid.terminates -o work/gcd.airr
```

Read the report before running the result. The equation uses `Nat.gcd_def`, the decrease uses `Nat.mod_lt` and the equivalence uses `Euclid.correct`. This export relies on `Quot.sound` and `propext`. Use the compatible policy only if those assumptions are acceptable.

Open `work/gcd.airr` and find the remainder and the two state updates. Append `print(gcd(48, 18))` on a new line. Run `airr run --offline work/gcd.airr` and expect `6`. The example exercises the Euclidean recurrence supported by `airr extract`. It does not imply support for arbitrary Lean programs.
