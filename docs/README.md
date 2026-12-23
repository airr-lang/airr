# AirR by Example

[Set up AirR](#setup) · [Edit in VS Code](vscode.md) · [Glossary](glossary.md) · [Rust quick reference](rust.md) · [TypeScript and Bun](typescript.md) · [C++](cpp.md)

**Can you break a sort without changing a single output price?** Four orders arrive as `A20 B10 C20 D10`. Lower prices go first. If prices tie, arrival order decides who gets served first.

1. Complete [setup](#setup). Save the first listing in [06 · Stable sort](by-example/06-sort.md#try-the-complete-sort) as `work/sort.airr`.
2. Run the two commands below. Look for `("B", "D", "A", "C")`.
3. In the comparison, replace `!xs[right - 1].le(xs[right])` with `xs[right].le(xs[right - 1])`. Run the check again. It should reject the exchange.
4. [Relax the stability claim](by-example/06-sort.md#break-just-one-comparison) to see the faulty result, then restore the original contract and fix the code.

```sh
airr check --offline --vc=native --vc-report work/sort.airr
airr run --offline work/sort.airr
```

| Rule | Prices | Order labels |
| --- | --- | --- |
| Swap only an inverted pair | 10, 10, 20, 20 | B, D, A, C |
| Also swap ties | 10, 10, 20, 20 | D, B, C, A |

The order labels expose a bug that a test of the price column misses. The contract explains why that bug matters even on batches you have never tried.

## Setup

Start with the [CPU installation](../README.md#quick-start). The ten chapters use the `core` build and the Rust toolchain. You can finish them without Python, Lean, Mathlib or a GPU. The examples assume you already use Rust iterators, traits, `Result` and Cargo.

Run commands from the checkout root. Put the release binary on your path and create a directory for your files. On Linux and macOS, use

```sh
export PATH="$PWD/target/release:$PATH"
mkdir -p work
airr -c 'print(6 * 7)'
```

In Windows PowerShell, use

```powershell
$env:Path = "$PWD\target\release;$env:Path"
New-Item -ItemType Directory -Force work
airr -c "print(6 * 7)"
```

Expect `42`. Each complete listing shows the filename to save. Create any parent directories first. Commands use a POSIX shell unless marked otherwise. `--offline` uses cached Cargo dependencies. If a package is missing, run the command once without that flag while online. Use a separate working checkout if you need to keep your source tree pristine.

**How to read the examples.** A run shows a result for one input. A check verifies code without running the script. [Contract checks](glossary.md#contract) cover inputs satisfying their stated assumptions. When an exercise asks for a rejection, restore the original before continuing. Device and external-tool exercises list their own prerequisites.

## Follow the orders

| Chapter | Question | Observe |
| --- | --- | --- |
| [01 · Scripts and tests](by-example/01-scripts.md) | What do four orders cost? | 14 in change, 8 units, 96 total |
| [02 · Median](by-example/02-median.md) | Can a statistic preserve input order? | `3.0` and an empty-batch error |
| [03 · Borrowing](by-example/03-borrows.md) | Which name writes back? | One change in a tuple and two rejected borrows |
| [04 · Errors and effects](by-example/04-errors.md) | Skip a bad row or stop? | Two callers of one validation rule |
| [05 · Contracts](by-example/05-contracts.md) | When is an index safe? | A bound the caller must establish |
| [06 · Stable sort](by-example/06-sort.md) | Can tied orders trade places? | A rejected exchange |
| [07 · Cost](by-example/07-cost.md) | When can a pass stop early? | 499,500 versus 999 comparisons |
| [08 · Compile time](by-example/08-compile-time.md) | Can field selection happen before data arrives? | Two runtime sums and a syntax transformation |
| [09 · Binary search](by-example/09-search.md) | Can a valid index still be wrong? | Hits, insertion points and three proof failures |
| [10 · Rust projects](by-example/10-rust.md) | How much Rust can stay in place? | A borrowed symbol and an async price lookup |

## Choose a task

For an unfamiliar term, jump to [proofs](glossary.md#reading-a-proof), [mathematics](glossary.md#mathematics), [tensors](glossary.md#data-and-tensors) or [device execution](glossary.md#device-execution).

| Task | Start after | What you need |
| --- | --- | --- |
| [Preview Rust beside AirR](vscode.md#preview-rust-side-by-side) | Setup | VS Code extension and [LSP](glossary.md#lsp) support |
| [Export a library for C++ and C](cpp.md) | Setup | AirR with `--cpp` and a C++20 compiler |
| [Debug AirR, C++ and Rust with LLDB](lldb.md) | Setup | LLDB and optionally the LLDB DAP extension for VS Code |
| [Read orders from JSON](topics/json.md) | 02 | Core |
| [Find UTF-8 byte ranges and square a large integer](topics/text.md) | 02 | Core |
| [Select rows and group revenue](topics/data.md) | 04 | Core, then the optional Polars adapter |
| [Run independent work in parallel](topics/parallel.md) | 04 | Core for particles, MLIR for the iterator example |
| [Broadcast a tensor and reuse a graph](topics/tensors.md) | 04 | Core, optionally [PJRT](glossary.md#pjrt) |
| [Check a kernel tail](topics/kernels.md) | Tensors | Core for checks, CUDA for device runs |
| [Split a product and differentiate it](topics/gradients.md) | Tensors | Core, optionally CUDA |
| [Audit a filter and replay its proof](topics/replay.md) | 05 | Core |
| [Find two sums of cubes for 1729](topics/proof-search.md) | Setup | Linux core, optionally CUDA |
| [Prove implications and negations in AirR](proofs/01-implications.md) | Setup | Core, optionally query |
| [Prove De Morgan's laws and check their premises](proofs/02-connectives.md) | Implications | Core, optionally query |
| [Prove a universal claim or give a witness](proofs/03-quantifiers.md) | De Morgan's laws | Core, optionally query |
| [Reuse proofs and tactics from airr_math](topics/airr-math.md) | Implications | Core |
| [Prove a bound on a family of sets](proofs/04-sets.md) | Quantifiers | Core, optionally query |
| [Use excluded middle and proof by contradiction](proofs/05-classical.md) | Quantifiers and sets | Core, optionally query |
| [Prove set equality and uniqueness](proofs/06-set-equality.md) | Classical logic | Core, optionally query |
| [Prove divisibility with witnesses and rewrites](proofs/07-divisibility.md) | Quantifiers and equality | Core, optionally query. Lean for two imports, Mathlib for the last one |
| [Reverse and compose relations](proofs/08-relations.md) | Sets and quantifiers | Core, optionally query |
| [Distinguish least and minimal elements](proofs/09-orders.md) | Relations | Core, optionally query |
| [Build a partition from equivalence classes](proofs/10-partitions.md) | Relations and families of sets | Core, optionally query |
| [Prove properties of function composition](proofs/11-functions.md) | Ordered pairs | Core, optionally query |
| [Recover an input and build a closure](proofs/12-inverses.md) | Functions | Core, optionally query |
| [Test when images preserve differences](proofs/13-images.md) | Functions and set equality | Core, optionally query |
| [Give a function as a witness](proofs/14-function-witnesses.md) | Function graphs and inverses | Core, optionally query |
| [Use induction on a natural number](proofs/15-induction.md) | Quantifiers and equality | Core, optionally query |
| [Update a divisibility witness by induction](proofs/16-inductive-divisibility.md) | Induction and divisibility | Core, optionally query |
| [Find a minimal element by induction](proofs/17-minimal-elements.md) | Partial orders and induction | Core, optionally query |
| [Carry a membership proof](proofs/18-subtypes.md) | Set subtypes and projections | Core, optionally query |
| [Count a set by a bijection](proofs/19-counting.md) | Zero, one and removal of a member | Core, optionally query |
| [Find a least element of a finite total order](proofs/20-finite-orders.md) | Apply counting rules to induction | Core, optionally query |
| [Extend an order at one point](proofs/21-order-extension.md) | Preserve a partial order and add comparisons | Core, optionally query |
| [Construct a relation by induction](proofs/22-relation-witnesses.md) | Predicate witnesses and total orders | Core, optionally query |
| [Reach every member in two steps](proofs/23-two-steps.md) | Induct with a predicate parameter | Core, optionally query |
| [Find a preimage on a finite set](proofs/24-finite-functions.md) | Injectivity and closure under a function | Core, optionally query |
| [Use a recursive function in a proof](proofs/25-factorial.md) | Factorials, powers and induction from four | Core, optionally query |
| [Square the previous value](proofs/26-squaring.md) | Adding exponents and repeated squaring | Core, optionally query |
| [Compare factorials with any fixed base](proofs/27-factorial-growth.md) | A starting index that depends on the base | Core, optionally query |
| [Sum the squares of odd numbers](proofs/28-odd-squares.md) | Induction with a common factor | Core, optionally query |
| [Reason about a real number](proofs/29-real-numbers.md) | Exact arithmetic and order | Core and Mathlib, offline package for queries |
| [Raise a real number to a natural power](proofs/30-real-powers.md) | Mixed real and natural expressions | Core and [Mathlib](proofs/29-real-numbers.md#import-mathlib), offline package for queries |
| [Prove Bernoulli's inequality](proofs/31-bernoulli.md) | Natural casts and monotonicity | Core and [Mathlib](proofs/29-real-numbers.md#import-mathlib), offline package for queries |
| [Take a constant outside a finite sum](proofs/32-real-sums.md) | Sequences and distributivity | Core and [Mathlib](proofs/29-real-numbers.md#import-mathlib), offline package for queries |
| [Import a theorem from a Lean file, Lake or Mathlib](topics/lean.md#import-a-theorem-from-lean) | 06 | Core and Lean, Lake for projects |
| [Prove an index bound in Lean](topics/lean.md#send-one-obligation-to-lean) | 09 | Core for export, Lean for external checking |
| [Write a compiler pass in Rust](topics/plugins.md) | 08 and 10 | Compiler sources and a trusted local crate |

For quick lookups, see the [Rust comparison](rust.md), [REPL, notebooks and C integration](tools.md) and [optional backend setup](../BUILD.md).
