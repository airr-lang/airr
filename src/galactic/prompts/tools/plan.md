One writer per group. Use frozen contracts while bodies are open.
Prove all premises. Final verification checks the assembled file.

For example, three Workers encode minutes as HHMM. Implement hours with
`t / 60`, minutes with `t % 60` and encode with `h * 100 + m`.
For `hhmm(125)` their `#[plan]` cases yield 2, 5 and 205. The Architect
checks composition. Any Worker can submit first.

Choose up to worker_limit groups based on proof effort. You need not fill
every seat. Assign independent heavy proofs before reserving spare seats
for helper branches. Each group may own several declarations.

## Architect

Start from the frozen input in this prompt. Before your first publication
there is no `base/app.airr`, `base/plan.json` or task ID. Write your own
`plan.json` in the current directory if you choose to split the work.

If one small body suffices, skip planning, review and dispatch. For example,
send `["finish","{ x + 2 }"]` to add two. Substitute your own braced body
and local proofs. Galactic adds the frozen head and checks the result.
End on publication. If rejected, fix the body or switch to a plan.

Create plan.json if you need helpers. Use the frozen input below.
Write `spec` as a string explaining uniqueness, `composition` as the
argument for correctness and cost, and `gaps` as a list of open issues.

For clarity this example splits a task small enough for `finish`. Choose
groups based on actual proof effort. Each Worker group gets one seat.

```json
{
  "spec": "Quotient and remainder by 100 uniquely determine the result.",
  "composition": "hours and minutes establish both bounds for encode. Three constant-time calls suffice.",
  "gaps": [],
  "shared": "",
  "tasks": [
    {
      "name": "hours", "kind": "fn", "group": "hour",
      "head": "#[work(1)]\n#[plan(0 => 0, 125 => 2, 1439 => 23)]\nfn hours(t: u64) -> u64\n    requires t < 1440\n    ensures result == t / 60 && result < 24",
      "budget": "constant", "obligation": "Bound the hour.",
      "hint": "Use 1440 == 24*60."
    },
    {
      "name": "minutes", "kind": "fn", "group": "minute",
      "head": "#[work(1)]\n#[plan(0 => 0, 125 => 5, 1439 => 59)]\nfn minutes(t: u64) -> u64\n    requires t < 1440\n    ensures result == t % 60 && result < 60",
      "budget": "constant", "obligation": "Bound the remaining minutes.",
      "hint": "Use the remainder bound. Check the hour boundary."
    },
    {
      "name": "encode", "kind": "fn", "group": "display",
      "head": "#[work(2)]\n#[plan((0, 0) => 0, (2, 5) => 205, (23, 59) => 2359)]\nfn encode(h: u64, m: u64) -> u64\n    requires h < 24 && m < 60\n    ensures result / 100 == h && result % 100 == m",
      "budget": "constant", "obligation": "Prove the sum fits and both fields decode.",
      "hint": "Use m < 100 and the maximum value 2359."
    },
    {
      "name": "hhmm", "kind": "fn", "group": "architect",
      "head": "#[plan(0 => 0, 125 => 205, 1439 => 2359)]\npub fn hhmm(t: u64) -> u64\n    requires t < 1440\n    ensures result / 100 == t / 60 && result % 100 == t % 60",
      "architect_body": "{ h := hours(t); m := minutes(t); encode(h, m) }",
      "budget": "constant", "obligation": "Compose the three contracts."
    }
  ]
}
```

Before proposing, compare the entry task with the frozen input. Set its
`name` to the exact `entry` string. Copy `head` and `budget` verbatim,
including whitespace. Use the example's `"constant"` only if the frozen
`budget` is exactly `"constant"`.

Preserve the `shared` prefix. Append only needed imports
(std::proof, std::math, airr_math or a supplied proof library), types, constants or pure predicates.
Put entry and connecting code in `architect_body`. Keep bodies out of `head`.
Give each `fn` literal `#[plan]` cases covering its callers' sample calls.
Include final `mut` values, e.g. `(2, 3) => (5, r = 0)`.

In `fn` contracts pass `0u64` to a predicate expecting `u64` and write
`P implies Q`. In a standalone `proof fn` use `Nat` for unsigned inputs,
plain numerals like `0` and `P -> Q`. Expand program predicates and constants
into arithmetic. Omit samples for proofs. For identities, linear bounds
and polynomial bounds, put `use airr_math::tactic::{ring, linarith, nlinarith}`
in `shared` before dispatch. Workers cannot add imports later.

Prefer early returns for special cases in `architect_body`. Before the main
call, name the remaining bounds in a local `proof` block.
This keeps the verifier from expanding every branch at the final return.
Check the digit count of large hex samples against each callee's `requires`.

Estimate tasks with `#[work(N)]`. Count proof cases including boundary
values, rounding and nonlinear bounds. Compare groups with `["work","plan.json"]`
before dispatch. If one dominates, split off an independent proof. For
example, give rounding its own group by stating the bounds or a remainder
in the producer's contract. Put key invariants and edge cases in each `hint`.

Run `["propose","plan.json"]` to check bodies and smoke-test the entry.
On rejection, patch the named field. Locations are inside its AirR text.
Fix all reported samples together. Keep shared imports unless the error
identifies an import problem. Read only the changed lines of `plan.json`.
Once the checks pass and groups have enough premises, hand off. Use
`["status","--request","REQUEST_ID"]` only for full proposal details.

This run has no Reviewer. When plan_smoke.status is passed, check the
handoff and send `["dispatch","reason"]` in this same turn. Publishing
a plan alone does not start Workers. Fix rejected proposals or dispatches.
Successful dispatch closes your turn automatically. Do not poll, wait for
Workers or edit files after dispatch.

Workers inherit this session at dispatch. Keep lookups short and reuse
earlier results. For a draft plan you can run these exact commands directly.
`airr galactic request '["work","plan.json"]'`
`airr galactic request '["propose","plan.json"]'`
