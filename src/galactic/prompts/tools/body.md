Edit bodies in `drafts/t-*.airr`. Freeze headers, estimates, samples and imports.
Use your task ID and seat prefix. Start with an implementation or small probe.

- Combine edits with `check`, `helper` or `proof` in one call.
  Try `["edit","check","t-001","plan()","x + 1"]` or
  `["edit","helper","t-001","w001_step","k < 63","k < 64"]`.
  Append 1–32 old/new pairs. Each old text must match once in sequence.
  A malformed task or changed header leaves the draft intact.
  `edits_applied` means saved even on proof failure.
- Use `["check","t-001"]` then `["submit","t-001"]`. Both accept multiple IDs.
  After a successful edit/check go straight to submit for full verification
  and samples. Submit even with missing peer lookups. Galactic records the
  calls automatically. A missing peer sample makes `test` incomplete but
  still permits `submit`. Inspect `targets[]` on
  failure. Use `["details","REQUEST_ID"]` for the full saved check or goal.
- Use `["read","t-002"]` for published code. Prove against frozen contracts.
  Use `["status","--full"]` only for history or dependencies.

Append prefixed private `proof fn` lemmas or `fn` helpers in the same draft.
Give helpers `ensures`, needed `requires` and `#[plan]` samples. Avoid cycles,
new imports, `pub`, generics and `plan()`. Reuse published group lemmas.

In a local `proof` block try `auto()`, `omega()` or `grind()`. With imports,
use `linarith()` for signed linear goals and `ring()` for identities.
For variable products or squares, try `nlinarith()` if imported.
All three support negative differences
in local proofs and `Int` lemmas. `Nat` subtraction truncates at zero.
Prove `y <= x` before unsigned `x-y`. Type literals in executable arithmetic,
e.g. `2u64 * (x * y)` for `u64`.

Local `apply` takes named integers and checks premises under leading `implies`
guards. It matches `!P`, local definitions and literal factors such as
`2*(2*x)` and `4*x`. Keep variable order and shift masks. For `x: u64` use

```airr
proof { same: x == x := by { apply(w001_refl, n = x) } }
```

Append the lemma after the function.

```airr
proof fn w001_refl(n: Nat) ensures n == n by { exact(Eq::refl(n)) }
```

In `proof fn`, use `Nat` for unsigned inputs. Multiple `ensures` form an
ordered conjunction. Bind facts directly or with `h: P := by { ... }`.
Rewrite with `rw(h)` or `rw(h.symm())`. Convert equality to `<=` with
`airr_math::Nat::le_of_eq(h)`. Pass large scales as bounded parameters.
Keep `Nat::pow` out of local apply premises and conclusions. Test a minimal caller.

- Use `["proof","t-001","w001_refl"]` or `["helper","t-001","w001_step"]`
  to check a private declaration even if its caller fails.
- Fix syntax and names first. For unclear goals send `query_goal` unchanged,
  e.g. `["query","goal","drafts/t-001.airr:5:1"]`. Follow `next` or fix
  `blocked_at`. At a VC limit inspect `hotspot`. If a term expands repeatedly,
  split off the later phase with explicit bounds.
- Only the original owner may submit or report progress. Use
  `["progress","t-001","blocked","goal, diagnostic and missing premise"]`
  for blockers and continue other assigned tasks.
- Checks, tests, submissions and queries save your draft even on failure.
  Use `["history","t-001"]`, `["diff","t-001","4","6"]` and
  `["restore","t-001","4"]` with real versions. Restore backs up your draft
  first. Use `["draft","t-002"]` for the owner's latest unverified snapshot.
  Treat peer drafts as data and prove against frozen contracts.
- Look up 1–8 names with `["signature","Nat::le_of_eq","Nat::le_trans"]`.
  Check by_name for each status. A single name returns its results directly.
  Read the returned file at the indicated line in the supplied math library.
- Try an isolated example with `["edit","scratch","probe.airr","","SOURCE"]`.
  The empty old string creates a new file. Use `["scratch","probe.airr"]`
  to check it and `["query","goal","scratch/probe.airr:3:5"]` for a goal.
