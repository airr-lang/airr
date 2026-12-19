# Working on AirR code from the terminal

Run the examples from the root of this checkout in a POSIX shell. Follow the
[quick start](README.md#quick-start) first, then use the binary you built.

```sh
export PATH="$PWD/target/release:$PATH"
airr query --help
```

The default build includes queries. If they are missing, build with the
`core,query` features using the [build instructions](README.md#choose-cli-queries-and-editor-support).
Queries read saved files. Save edits before querying again. A running
[compiler service](docs/tools.md#repeat-a-check-on-linux) can reuse indexes.
Pass `--server=off` to run locally.

Use `qty := vec![3, 1, 2]` to declare a variable and `qty = ...` to update it.
Keep `raises E -> T` and `raise error` for fallible functions. Callers get a
`Result<T, E>` and can propagate errors with `?`. See the [Rust quick reference](docs/rust.md)
and [handling both match arms](docs/by-example/02-median.md#raise-the-threshold).

## Trace a call before editing

Start with the [orders example](examples/basics/orders.airr). Use a small search root and a
result limit when you only need a few locations.

```sh
airr query outline examples/basics/orders.airr
airr query search bill --root examples/basics --limit 5 --json
airr query inspect examples/basics/orders.airr:7:15 --json
airr query type examples/basics/orders.airr:7:15 --json
airr query def examples/basics/orders.airr:7:15 --json
airr query refs examples/basics/orders.airr:22:4 --root examples/basics --jsonl
```

The call to `bill` on line 7 returns `Result<i64, SaleError>`. Its declaration
on line 22 uses `raises SaleError`. Read both before changing error handling.
References exclude the declaration. If the file has changed, get fresh
positions from the outline.

- `outline` and `search` use a lexical index. Search ranks exact, prefix,
  substring and subsequence matches. Other symbol queries accept an exact
  declaration name or a file position. If a name is ambiguous, retry with
  the returned file, line and column.
- Use `impl` at a trait, method or call to find possible implementations.
  Generic and dynamic calls can have several targets. Even one remaining
  candidate can depend on a bound.
- `--root` sets the workspace search directory. File arguments and relative
  output paths use the caller's working directory. Search skips ignored
  paths, hidden directories, `target` and `node_modules`.

## Read query results

Version 1 uses one-based lines and Unicode character columns. Byte ranges
start at zero in the original UTF-8 file and exclude `byte_end`. Preserve
line endings when checking those ranges.

`--json` returns a single object with a `results` array. `--jsonl` emits one
object per `result`, or one record with `result: null` for an empty answer.
Check the metadata before using a location.

| Field | How to use it |
| --- | --- |
| `status` | `ok` has results. Inspect `candidates` before choosing. `not_found` means no match in scope. `incomplete` means analysis could not answer. |
| `incomplete` | Some information is missing. A broken file can still yield useful locations. |
| `truncated` | Increase `--limit` (default 50) or narrow the search before assuming you have every result. |

A query exits with 0 even for empty or partial results, 1 for an input failure
and 2 for invalid usage. Errors go to stderr. A successful query does not
verify the program.

## Check a contract

In [How many more make ten?](use-cases/math.md), the user supplies the function
signature and the `requires` and `ensures` clauses. Implement the body, keep
those three lines unchanged, and run the check. If the contract seems wrong,
show the user a concrete example before proposing a change.

Start with `airr check --offline --vc-report FILE` to inspect
[verification conditions](docs/glossary.md#vc). The default `--vc=z3_without_native`
tries native proofs first and trusts [Z3](docs/glossary.md#z3) for unresolved goals. The report
counts those goals under `trusted_z3`. Use `--vc=native` when you need
locally checked evidence. An open native goal can mean a missing assumption,
a false claim or a limit of the prover. Read the facts above `⊢` and the
goal after it. A `counterexample` gives concrete values that violate that
goal. The search is limited, so a missing example tells you nothing about
whether the claim holds. Fix the first error and rerun the file.

- Check grouping before adding assumptions. In `a % 9 * b % 9`, multiplication
  by `b` can overflow. The [bounded product](docs/by-example/05-contracts.md#can-multiplying-two-remainders-overflow)
  uses `(a % 9) * (b % 9)` and replays locally. Bounds alone can miss
  relationships between factors. More complex claims can need intermediate
  lemmas or explicit tactics.
- A by-value parameter can change locally. Write `mut` on both the parameter
  and the argument only when the caller should see the update.
- In `ensures`, `x` is the final value and `old(x)` is the entry value.
  For `x = x + 1` on an `i64`, prove `x < i64::MAX` before the addition.
- Try a wrong implementation against the same contract. The
  [digit sum example](docs/by-example/05-contracts.md#is-the-contract-strong-enough)
  shows how a wrong answer can satisfy every clause.
- Run `airr test --offline FILE` separately. Tests can see top-level script
  bindings. Use distinct local names to avoid shadowing them.

## Finish an open proof

This example uses `jq`. Save an unfinished proof. The first check should exit
with 1 and write one diagnostic to stdout.

```sh
work=$(mktemp -d)
cat > "$work/keep.airr" <<'AIRR'
proof fn keep(P: Prop)
    ensures P -> P
by {
    intro(p)
}
AIRR
cp "$work/keep.airr" "$work/original"
airr check --offline --diagnostics=jsonl "$work/keep.airr" > "$work/error.jsonl" || test "$?" -eq 1
jq '.proof_state' "$work/error.jsonl"
```

The goal is `P`, the local `p` has type `P`, and `proof_state.suggestions`
contains `exact(p)`. For an unfinished block, `insertion: true` and equal
`byte_start` and `byte_end` mark the position immediately before its closing
delimiter. Use the reported line and column. Targeting `intro(p)` would
replace that step and lose `p`.

```sh
at=$(jq -er 'select(.insertion and .byte_start == .byte_end) | "\(.file):\(.line):\(.column)"' "$work/error.jsonl")
step=$(jq -er '.proof_state.suggestions[0] // empty' "$work/error.jsonl")
airr query goal "$at"
airr query suggest "$at" --limit 2
airr query try "$at" 'exact(missing)' "$step" --json > "$work/trials.json"
jq '.results[] | {step, outcome, goals: .after.goals, error}' "$work/trials.json"
```

Each quoted step runs independently from the saved position. Results keep
input order up to `--limit`. Even a failed trial can return exit code 0 and
`status: "ok"`. Inspect each `results[].outcome`. A `failed` row has an
`error`. For `progress`, inspect `after.goals`. An `unchanged` step left
the state as it was. A `closed` row with `after.goals: []` completes the
current branch. A query can still be `incomplete` when another candidate
failed. On `suggest`, `local_only: true` means the first-order search was
unavailable. The returned steps still passed replay.

Apply the successful step to the same snapshot. Here the brace is on a line
of its own, so insert a new line before it. In an editor use the zero-width
byte range. If the file changed, rerun the check to get fresh positions.

```sh
line=$(jq -r '.line' "$work/error.jsonl")
jq -e --arg step "$step" 'any(.results[]; .step == $step and .outcome == "closed" and .after.goals == [])' "$work/trials.json" &&
    cmp -s "$work/original" "$work/keep.airr" &&
    awk -v n="$line" -v step="$step" 'NR == n {print "    " step} {print}' "$work/original" > "$work/fixed.airr" &&
    mv "$work/fixed.airr" "$work/keep.airr" &&
    airr check --offline --diagnostics=jsonl "$work/keep.airr"
```

The final check should exit with 0. Trials ignore the continuation after the
chosen step. When replacing an existing step, review any remaining steps
that depend on it.

## Fix a spelling error and verify the edit

Work on a temporary copy of [change.airr](examples/basics/change.airr).
The last command in this block should exit with 1.

```sh
work=$(mktemp -d)
sed 's/paid - unit_price/paid - unit_prcie/' examples/basics/change.airr > "$work/change.airr"
airr check --offline --diagnostics=jsonl "$work/change.airr"
```

Read the first diagnostic on stdout. For `name.undeclared`, review the
suggestions. Confirm the file and verify that the bytes at the suggested
range still equal `old`. If they changed, rerun the check. Here the intended
replacement is `unit_price`. Apply it once, then rerun the same check. A
clean check exits with 0 and prints nothing.

```sh
sed 's/paid - unit_prcie/paid - unit_price/' "$work/change.airr" > "$work/fixed.airr"
mv "$work/fixed.airr" "$work/change.airr"
airr check --offline --diagnostics=jsonl "$work/change.airr"
```

Add one regression test to this copy. Use `--list` to find its full name for
`--exact`. Confirm that the summary says `1 passed` and `0 filtered out`.

```sh
cat >> "$work/change.airr" <<'AIRR'

#[test]
fn change_for_three_items() {
    assert_eq(change, 14)
}
AIRR
airr test --offline "$work/change.airr" --list
airr test --offline "$work/change.airr" change.change_for_three_items --exact
```
