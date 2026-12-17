# How do I use a proof as a function?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#proposition) · No Lean installation required. The optional goal queries use the `query` feature included by the default [build script](../../README.md#quick-start).

Suppose a valid ticket opens a gate. The gate stayed shut. Can the ticket have been valid? We will prove a more general version of this argument, then add a second condition.

The five theorem names follow the introduction to Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/IntroLean.html). You can work through the AirR proofs here independently.

## Start with one fact

`P: Prop` names a statement. A value `h: P` is evidence that the statement holds. If the goal is exactly `P`, you already have the proof.

`work/first.airr`

```rust
proof fn extremely_easy(P: Prop)
    requires h: P
    ensures P
by {
    exact(h)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/first.airr
airr query goal work/first.airr:5:5
```

Look for `"status":"checked"` and `"used":[]`. The proof uses the stated premise and needs no axioms. The query shows the state **before** `exact(h)`. Read `h : P` as the evidence you have and `⊢ P` as the goal.

Replace the whole `by { … }` block with `{ h }` and check again. Both forms give the same proof. Try `{ f }` to see `unknown local f`, then restore `{ h }`.

## Chapter 1 · Chain two implications

Read `P -> Q` as “if P, then Q”. Given evidence of `P`, call that implication to get evidence of `Q`. Older examples use the equivalent spelling `implies(P, Q)`.

`work/chain.airr`

```rust
proof fn very_easy(P: Prop, Q: Prop)
    requires h1: P -> Q
    requires h2: P
    ensures Q
{
    h1(h2)
}

proof fn easy(P: Prop, Q: Prop, R: Prop)
    requires h1: P -> Q
    requires h2: Q -> R
    requires h3: P
    ensures R
{
    h2(h1(h3))
}
```

```sh
airr check --offline work/chain.airr
```

Both proofs should pass. In `very_easy`, reverse the call to `h2(h1)`. AirR reports `expected a function` because `h2` proves `P`. Restore `h1(h2)`. In `easy`, read from the inside out. The inner call gives `Q`, which is exactly what `h2` needs to produce `R`.

## Sections 3.1 and 3.2 · Prove a negation

Let `P` mean the ticket is valid, `Q` mean the gate opens and `R` mean the gate stayed shut. Make both rules explicit. A valid ticket opens the gate, and an open gate rules out `R`. Given `R`, prove that the ticket was invalid.

`!P` means `P -> False`. To prove it, assume `P` and derive a contradiction. Each `intro` names the next premise.

`work/negation.airr`

```rust
proof fn two_imp(P: Prop, Q: Prop, R: Prop)
    requires h1: P -> Q
    requires h2: Q -> !R
    ensures R -> !P
by {
    intro(r)
    intro(p)
    q: Q := h1(p)
    exact(h2(q, r))
}
```

```sh
airr check --offline work/negation.airr
```

After `intro(r)`, the goal is `!P`. After `intro(p)`, it is `False`. The line `q: Q := h1(p)` names an intermediate proof. Now `h2(q)` proves `!R`, so giving it `r` completes the contradiction. Try removing `, r` from the last call. The diagnostic says `expected False, got !R`. Put `, r` back.

## Example 3.2.4 · Work backward from a contradiction

This time, let `P` mean the ticket is valid, `Q` mean the gate has power and `R` mean the gate opens. The rule needs **both** conditions. If the gate failed to open and the ticket was valid, show that the gate lacked power.

Read `P -> Q -> R` as `P -> (Q -> R)`. With a ticket `p`, the call `h(p)` still needs power. With both inputs, `h(p, q)` gives `R`. Parentheses on the left change the rule. A proof of `(P -> Q) -> R` takes a whole implication as its first argument.

`work/gate.airr`

```rust
proof fn Example_3_2_4(P: Prop, Q: Prop, R: Prop)
    requires h: P -> Q -> R
    ensures !R -> P -> !Q
by {
    intro(no_r)
    intro(p)
    intro(q)
    step: Q -> R := h(p)
    apply(no_r)
    exact(step(q))
}
```

```sh
airr check --offline work/gate.airr
airr query trace work/gate.airr
```

Use `query trace` to follow the whole proof. Each step shows the goals `before` and `after` it runs. The last three steps show how to work backward from `False`. Use `query goal` as in the first example when you want the local assumptions or a suggestion at one position.

| Step | Before | After | Why the step works |
| --- | --- | --- | --- |
| `step: Q -> R := h(p)` (shown as `have`) | `False` | `False` | Supplying just `p` leaves a rule that still needs `Q`. |
| `apply(no_r)` | `False` | `R` | The rule `no_r` can produce `False` if we supply `R`. |
| `exact(step(q))` | `R` | `no goals` | The assumed power and the valid ticket imply the gate opens. |

## What if I get stuck?

Change line 10 of `work/gate.airr` to `exact(step(p))` and save it. The check should fail with `expected Q, got P`. Look at the goal just before that step.

```sh
airr check --offline work/gate.airr
airr query goal work/gate.airr:10:5
airr query suggest work/gate.airr:10:5 --limit 2
```

The goal is `R`. You have `p : P`, `q : Q` and `step : Q -> R`. The rule needs `q`. Compare the first two suggestions without changing the file.

```sh
airr query try work/gate.airr:10:5 'exact(step(q))' 'apply(step)'
```

Both trials start from `R`. The first says `closed` and shows `after  no goals`. The second says `progress` and leaves `Q` to prove. You could follow it with `exact(q)`.

Replace line 10 with `exact(step(q))`, save, and check the whole file.

```sh
airr check --offline work/gate.airr
```

If you deleted line 10 instead, point the queries at the closing `}` to try the next step after `apply(no_r)`. For automation, see [how to use the diagnostic position and JSON results](../../agent-doc.md#finish-an-open-proof).

For a shorter proof, replace the last three steps after `intro(q)` with `exact(no_r(h(p, q)))` and check again.

Next, [prove both directions of an equivalence](02-connectives.md) or [import a proof from Lean](../topics/lean.md#import-a-theorem-from-lean).
