# AirR glossary

[Guide](README.md) · [VS Code workflow](vscode.md) · [Build options](../BUILD.md)

[Contracts](#contracts-and-verification) · [Proofs](#reading-a-proof) · [Mathematics](#mathematics) · [Compiler and editor](#compiler-and-editor) · [Data and tensors](#data-and-tensors) · [Devices](#device-execution)

| If you are reading… | Start here |
| --- | --- |
| `VC core=… linear_cases=… trusted_z3=0` | [VC](#vc) · [Z3](#z3) · [Replay](#replay) |
| `⊢ P` or `"used":[]` | [Goal](#goal) · [Tactic](#tactic) · [Axiom](#axiom) |
| `T: TotalPreorder` | [TotalPreorder](#totalpreorder) · [Stable permutation](#stable-permutation) |
| A Rust preview | [LSP](#lsp) · [Lowering](#lowering) · [IR](#ir) |
| An XLA build command | [StableHLO](#stablehlo) · [PJRT](#pjrt) |
| A CUDA example | [SIMT](#simt) · [Tile](#tile) · [TensorIR](#tensorir) |

## Contracts and verification

### Contract

A function's agreement with its callers. A **precondition** (`requires`) says what the caller must establish. A **postcondition** (`ensures`) says what the function must deliver on those inputs. `result` is the return value and `old(xs)` is the value of `xs` on entry. [Make ten](../use-cases/math.md) or [check an indexed read](by-example/05-contracts.md).

### VC

A **verification condition** is one statement the checker needs to establish. Reading `xs[i]` can generate a goal such as `i < xs.len()`. A single function may generate many VCs, including checks for overflow and for each promise in its contract. `--vc-report` summarizes how they were handled.

### Z3

[Z3](https://github.com/Z3Prover/z3) is an external solver for logical formulas. The default `--vc=z3_without_native` tries AirR's native checker first and can trust Z3 for remaining goals. `trusted_z3` counts those decisions. A zero count means no VC depended on a trusted Z3 answer. Use `--vc=native` to require local checking. [Read a report](../agent-doc.md#check-a-contract).

### Counterexample

One input that satisfies the assumptions but violates a claim. A failed proof can also mean the checker needs another fact or cannot handle a particular step. A missing counterexample leaves the question open. [Try a broken booking rule](../use-cases/web.md).

### Invariant

A statement that holds before a loop starts and survives each complete iteration. `decreases` tracks a quantity that gets smaller and has a lower bound, explaining why the loop stops. In [binary search](../use-cases/database.md) the quantity is the width `hi - lo`.

### Replay

Recheck saved evidence against the current verification conditions. `--emit-vc` writes the evidence and `--replay-vc` reads it. [Change the filter](topics/replay.md) to see why a previous proof can stop applying.

### TotalPreorder

An AirR trait for a comparison `le`. Its proofs establish **totality** (for every pair, at least one of `a.le(b)` and `b.le(a)` holds) and **transitivity** (if `a ≤ b` and `b ≤ c`, then `a ≤ c`). Both directions can hold for distinct records. Orders A and C tie when both cost 20. [Implement the comparison](by-example/06-sort.md).

### Stable permutation

A rearrangement that keeps every original item and preserves the relative order of ties. Sorting `A20 B10 C20 D10` by price should yield `B D A C`. Checking only the four prices misses a swap of A and C. [Break the tie rule](by-example/06-sort.md#break-just-one-comparison).

## Reading a proof

### Proposition

A statement that can be proved. `P: Prop` names a proposition and `h: P` names evidence for it. In a `proof fn`, the `ensures` clause states the theorem to prove. [Use a premise](proofs/01-implications.md).

### Goal

The statement still to prove. In `airr query goal` output, read the facts above `⊢` as your available assumptions and the expression after it as the target. For `h: P` and `⊢ P`, `exact(h)` finishes the proof.

### Connectives

`P && Q` needs both statements. `P || Q` needs one. `!P` rules out P. An implication `P -> Q` turns evidence of P into evidence of Q. An equivalence needs both directions. [Try De Morgan's laws](proofs/02-connectives.md).

### Predicate

A condition that becomes a proposition once you supply a value. For example, `x < 5` is a condition on x. A [set](proofs/04-sets.md) can be described by a membership predicate.

### Quantifiers

`forall` asks for a proof covering every allowed value. `exists` asks for at least one value with the required property. [Compare the two goals](proofs/03-quantifiers.md).

### Witness

A value supplied to prove an existence claim. To show 3 divides 12, choose 4 and prove `12 = 3 × 4`. A witness can also be a [function](proofs/14-function-witnesses.md). A [search worker](topics/proof-search.md) can propose candidates that AirR checks separately.

### Tactic

A proof instruction. `intro` brings an assumption into scope, `apply` uses a rule and leaves its premises to prove, `rw` rewrites by an equality, and `exact` supplies a proof of the current goal. [Reuse tactics from airr_math](topics/airr-math.md).

### Induction

Prove a starting case, then prove a step using the previous case as an **induction hypothesis**, often named `ih`. `cases` splits the possibilities without giving you that hypothesis. [Sum powers of two](proofs/15-induction.md).

### Proof kernel

The part of AirR that checks proof terms against the rules of the logic. A tactic or external worker may help find a proof. The kernel checks the resulting evidence. A [GPU kernel](#gpu-kernel) is a program that runs on a device.

### Axiom

A statement admitted without a proof. `--proof-axioms=airr-strict` allows no axioms. `lean-compatible` permits a specific set of Lean axioms. In `--proof-report`, `allowed` lists what the policy permits and `used` records actual dependencies. This is separate from the [Z3 count](#z3) for contracts. [Inspect classical logic](proofs/05-classical.md).

### Lean

A proof assistant. AirR can [import declarations from Lean or send a goal to Lean](topics/lean.md). **Lake** manages Lean packages and builds. **Mathlib** is a library of mathematical definitions and theorems written in Lean. Most introductory AirR proofs use the bundled checker alone.

## Mathematics

### Equality and extensionality

Extensionality proves objects equal by comparing their behavior. For [sets](proofs/06-set-equality.md), show that each element belongs to one exactly when it belongs to the other. For functions, show they agree on every input.

### Relation

A condition on a pair of values. A flight from A to B can be written as `R(A, B)`. An equivalence relation is reflexive, symmetric and transitive. It groups elements into disjoint [equivalence classes](proofs/10-partitions.md).

### Order

A partial order is reflexive, transitive and antisymmetric. Antisymmetry says that if both comparisons hold, the elements are equal. A total order also compares every pair. A [TotalPreorder](#totalpreorder) permits distinct tied elements. In a partial order a **least** element is below every element, while a **minimal** element has nothing strictly below it. [Compare sets by inclusion](proofs/09-orders.md).

### Bijection

An injection sends distinct inputs to distinct outputs. A surjection reaches every element of the target. A bijection does both, pairing elements one to one. You can [count a finite set](proofs/19-counting.md) by pairing its members with consecutive indices.

### Image and preimage

The image of a set collects its outputs under a function. The preimage of a set collects all inputs whose outputs land there. Several inputs can have the same output. [Try set difference](proofs/13-images.md).

### Subtype

A value bundled with evidence that it satisfies a condition. For a set subtype, an element comes with proof of membership. [Carry that proof through a calculation](proofs/18-subtypes.md).

### Nat and Real

`Nat` ranges over the natural numbers starting at zero. `Nat::succ(k)` is `k + 1`. In the [real-number tutorials](proofs/29-real-numbers.md), `Real` denotes exact mathematical real numbers imported from Mathlib. A runtime `f64` calculation can round even when the real-number identity is exact.

## Compiler and editor

### CLI and REPL

The command-line interface (CLI) accepts commands such as `airr check` and `airr run`. The read–evaluate–print loop (REPL) keeps an interactive session open between expressions. [Try the tools](tools.md).

### LSP

The **Language Server Protocol** lets an editor ask questions about open files. The VS Code extension starts `airr lsp` for features such as completion, navigation and inlay hints (small labels for inferred types and argument names). AirR also provides a Rust preview over this connection. [Try the side-by-side workflow](vscode.md).

### IR

An **intermediate representation** stores a program in a form the compiler can analyze or transform. **Checked IR** in the [Rust preview](vscode.md#choose-a-rust-representation) shows Rust generated from checked operations and blocks. **MLIR** provides infrastructure for working with several kinds of IR.

### Lowering

Translating a program into a representation closer to execution. The **Structured** Rust lowering aims to preserve names and control flow. **Auto** can choose the checked-IR path when needed. [Compare the two](vscode.md#choose-a-rust-representation).

### AOT and JIT

**Ahead-of-time** compilation builds an artifact before you run it. **Just-in-time** compilation prepares code during execution. For example, `jit` can turn a [traced tensor graph](topics/tensors.md#trace-once-and-call-twice) into a callable you reuse.

### Plugin

A separately loaded component. A [compiler plugin](topics/plugins.md) can transform a program during compilation. A [PJRT plugin](#pjrt) supplies device support for executing a tensor graph. They have different interfaces and setup steps.

## Data and tensors

### Missing values

[Table queries](topics/data.md) use `NA` for a missing cell. `None` is the absent case of an option. A JSON key can also be present with a [`null` value](topics/json.md). AirR's `NULL` is the unit value. `NaN` is a floating-point value and can survive missing-value removal.

### UTF-8

A text encoding in which a character can take several bytes. In `Café` the final letter takes two bytes. A match after the word begins at a different byte offset than a count of the four characters suggests. [Inspect the offsets](topics/text.md).

### Tensor

An array with a **shape** (length of each axis) and a **dtype** (element type). A tensor of shape `[2, 3]` contains six values. **Broadcasting** lets one three-element bias supply offsets for both rows. [Predict the result](topics/tensors.md).

### Trace

Record a graph of operations for inputs described by shapes and element types. A new batch with matching specifications can reuse the graph. [Trace once and call twice](topics/tensors.md#trace-once-and-call-twice).

### Shard

One part of work split across workers. Splitting a 49-term dot product into 24 and 25 terms gives two partial sums. Combine them before adding the bias. [Try both orders](topics/gradients.md).

### JVP and VJP

A **Jacobian–vector product** (JVP) sends an input direction forward to give an output change to first order. A **vector–Jacobian product** (VJP) sends output sensitivities backward to the inputs. [Compare both directions through ReLU](topics/gradients.md#differentiate-through-relu), which replaces negative inputs with zero.

## Device execution

### XLA

**Accelerated Linear Algebra**, a compiler for tensor computations. For the [XLA example](topics/tensors.md#optional-xla-comparison), AirR prepares the computation in StableHLO and uses a PJRT plugin for the selected device.

### StableHLO

[StableHLO](https://openxla.org/stablehlo) describes tensor operations in a portable form. It carries the computation between tools. The [AirR XLA setup](../BUILD.md#xla-and-pjrt) uses `stablehlo-opt` and `stablehlo-translate`.

### PJRT

OpenXLA's [device interface](https://openxla.org/xla/pjrt). A plugin implements it for a particular target. For example, `AIRR_PJRT_CPU_PLUGIN` points to the library used by the CPU example. A GPU plugin is a separate installation.

### GPU kernel

A function launched on a graphics processing unit. The host prepares inputs and starts the work. [Checking a kernel](topics/kernels.md) can establish properties before launch. Running it on NVIDIA hardware requires the appropriate [CUDA tools](../BUILD.md#cuda).

### SIMT

[Single instruction, multiple threads](https://docs.nvidia.com/cuda/cuda-programming-guide/01-introduction/programming-model.html). Each thread runs the kernel with its own index. In the [five-element example](topics/kernels.md#add-five-numbers-two-ways), a guard prevents three extra threads from writing beyond the data.

### Tile

A block of elements processed together. An AirR `#[tile]` kernel describes loads, operations and stores on blocks. With width four and five inputs, the second tile contains one valid value. The [Tile example](topics/kernels.md#add-five-numbers-two-ways) uses padding and the cuTile writer.

### TensorIR

[NVIDIA TensorIR](https://github.com/NVIDIA/tensor-ir) translates tensor computations to CUDA Tile IR. AirR's [tensor graph example](../examples/tensor/tensor_ir.airr) selects this path with `backend = "tensor_ir"`. The [CUDA setup](../BUILD.md#cuda) lists the build and runtime paths.
