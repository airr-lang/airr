For AirR, pass one array as `args` to the `airr` tool. You can also put it
in request.json and run `airr galactic tool`. Use your own declaration names.

- Start with a small helper, its contract and a #[plan] row. Connect the
  entry early. Keep the supplied predicates, samples and entry contract.
  Use typed literals like 0u64. Use plan() for unfinished bodies.
- Use `["edit","check","scale","plan()","x * 2u64"]` to apply 1–32 unique
  old/new pairs in order and check one body. A syntax or layout error leaves
  the file intact. If applied is true, use the returned proof diagnostic.
- `["check","--target","scale"]` assumes peer contracts. Recheck callers
  after changing contracts. Use `["test","--target","scale"]` to run samples
  against peer rows. Resolve every missing input. Use `["check","--all-targets"]`
  for an independent sweep and `["preflight"]` for layout alone.
- Inspect counterexamples first. After a repeated error try
  `["query","goal","PATH","--target","scale","--brief"]` with the draft path.
  Use `["signature","Nat::le_of_eq"]` or `["query","search","le_of_eq","--limit","5"]`.
  Limit searches with --root and a draft-relative material directory.
- For a reduction limit, try an early return and prove a smaller fact.
  Import nlinarith for products, linarith for signed bounds and ring for
  identities from airr_math::tactic. Nat subtraction truncates at zero.
  Prove unsigned subtraction bounds. Apply separate lemmas by name in a
  local proof, e.g. apply(bound, n = x, k = 1).
- `["history"]` lists recent checks. `["restore","12"]` restores a real
  AirR snapshot after saving a backup. Reread the file before editing.
  Finish with whole-file `["plan"]`, `["check"]` and `["test"]`.
