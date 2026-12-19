# How do I prove something about every ticket?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#quantifiers) · Start with [implication](01-implications.md) and [equivalence](02-connectives.md). All seven proofs run without Lean. The optional goal queries need the `query` feature.

Suppose the gate accepts no ticket. Can you prove that **every** ticket fails its check? Can you also work backward from the rule for each ticket to the claim that none gets through?

This is the first quantifier negation law in Chapter 2 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap2.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)). We'll build the proof from two small operations.

## Use a rule at one value

Let `T` stand for a type of tickets. A **predicate** `P: fn(T) -> Prop` gives a statement for each ticket. Read `P(a)` as “ticket a passes”. The notation `forall |x: T| P(x)` says every ticket passes. Use that proof like a function.

The bars introduce a name, just as in an AirR closure. The scope extends to the end of the current expression. In `forall |x: T| P(x) -> Q(x)` both predicates refer to the same ticket. In `(forall |x: T| P(x)) -> R` the premise is the entire rule. Write `forall |x: T, y: T|` to name two tickets in order.

`work/specialize.airr`

```rust
proof fn specializeAt<T: Type>(P: fn(T) -> Prop, a: T)
    requires all: forall |x: T| P(x)
    ensures P(a)
by {
    exact(all(a))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/specialize.airr
airr query goal work/specialize.airr:5:5 --json
```

Look for `"status":"checked"` and `"used":[]` in the report. The query shows the goal `P(a)` and suggests `exact(all(a))`. The variable `x` lives only inside the formula. The argument `a` supplies its value.

Try `all(P)`. AirR reports `expected T, got fn(T) -> Prop`. The rule needs a ticket. Restore `all(a)`.

## Give a witness

To show that some ticket passes, supply a ticket **and** evidence that this ticket passes. The ticket is called a witness.

`work/witness.airr`

```rust
proof fn exhibit<T: Type>(P: fn(T) -> Prop, a: T)
    requires pa: P(a)
    ensures exists |x: T| P(x)
by {
    apply(Exists::intro, a)
    exact(pa)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/witness.airr
```

Remove `exact(pa)` and check again. After you select `a`, the remaining goal is `P(a)`. Restore the line, or replace both steps with `exact(Exists::intro(a, pa))`.

## Prove that nobody gets through

Read the two sides of the equivalence aloud. “There is no ticket that passes” puts the negation outside `exists`. “Every ticket fails” puts it inside `forall`.

`work/none.airr`

```rust
proof fn noneIff<T: Type>(P: fn(T) -> Prop)
    ensures !(exists |x: T| P(x)) <-> forall |x: T| !P(x)
by {
    apply(Iff::intro)
    intro(none)
    intro(a)
    intro(pa)
    exact(none(Exists::intro(a, pa)))

    intro(every)
    intro(some)
    apply(Exists::elim, some)
    intro(b)
    intro(pb)
    exact(every(b, pb))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/none.airr
airr query trace work/none.airr
```

Read the `before` and `after` goals for each step. The first step, `apply(Iff::intro)`, gives two directions to prove. Watch what happens to the same goal, `forall |x: T| !P(x)`, in each direction.

**Forward.** Assume `none`. To prove a universal statement, pick an arbitrary ticket with `intro(a)`. Assume it passes. Now `Exists::intro(a, pa)` gives exactly what `none` rules out.

**Backward.** Assume `every` and suppose some ticket passes. Use `apply(Exists::elim, some)` to prove the goal for an arbitrary witness and its evidence. The two introductions name these `b` and `pb`. Applying `every` to both yields `False`.

There is a shortcut. Before `intro(b)`, the goal is exactly the type of `every`. AirR can check this local evidence even when the quantified goal is outside the scope of first-order lemma search.

```sh
airr query suggest work/none.airr:13:5
airr query try work/none.airr:13:5 'exact(every)'
```

To keep the shortcut, replace lines 13 through 15 together with `exact(every)`. The trial stops after that step. Leaving the next two lines in place would refer to a witness you no longer introduce. Run `airr check --offline work/none.airr` after saving.

| Step | Before | After |
| --- | --- | --- |
| `intro(a)` | `forall \|x: T\| !P(x)` | `!P(a)` |
| `intro(pa)` | `!P(a)` | `False` |
| `apply(Exists::elim, some)` | `False` | `forall \|x: T\| !P(x)` |
| `intro(b)` | `forall \|x: T\| !P(x)` | `!P(b)` |
| `intro(pb)` | `!P(b)` | `False` |
| `exact(every(b, pb))` | `False` | `no goals` |

Notice the shortcut just after `apply(Exists::elim, some)`. The goal now matches `every` exactly. Replace the last three steps with `exact(every)` and run the trace again. Look for `[closed]` and `after  no goals`. You can also replace the last four steps of the original proof with `exact(Exists::elim(some, every))`.

Try using `a` instead of `b` in the original last line. AirR reports `unknown proof declaration a`. The first direction has ended, so its arbitrary ticket is out of scope. Restore `b`.

## Carry a witness through a rule

Suppose every ticket that passes also opens the gate. If some ticket passes, show that some ticket opens the gate. Here `Q` is the second predicate.

`work/transfer.airr`

```rust
proof fn mapExists<T: Type>(P: fn(T) -> Prop, Q: fn(T) -> Prop)
    requires step: forall |x: T| P(x) -> Q(x)
    requires some: exists |y: T| P(y)
    ensures exists |z: T| Q(z)
by {
    apply(Exists::elim, some)
    intro(a)
    intro(pa)
    qa: Q(a) := step(a, pa)
    exact(Exists::intro(a, qa))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/transfer.airr
```

The line `qa: Q(a) := step(a, pa)` applies the rule to the very ticket you obtained from `some`. The last line packages it with its new evidence. Outside this case you know that a suitable ticket exists. You cannot use the local name `a` there.

## Refute a universal claim

One failing ticket refutes “every ticket passes”. Inside the case, `all(a)` says that this ticket passes and `no_pa` rules that out.

`work/counterexample.airr`

```rust
proof fn counterexample<T: Type>(P: fn(T) -> Prop)
    requires bad: exists |x: T| !P(x)
    ensures !(forall |x: T| P(x))
by {
    intro(all)
    apply(Exists::elim, bad)
    intro(a)
    intro(no_pa)
    exact(no_pa(all(a)))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/counterexample.airr
```

This proves one direction of the second negation law. Going from a denial of `forall |x: T| P(x)` to a witness for `!P(x)` requires additional reasoning in general. See how to [obtain a counterexample](05-classical.md#obtain-a-counterexample) using proof by contradiction.

## Let the witness depend on the input

For every natural number `n`, find a number equal to it. The order of the quantifiers lets you see the input before choosing the witness.

`work/numbers.airr`

```rust
proof fn sameNumber()
    ensures forall |n: Nat| exists |m: Nat| m == n
by {
    intro(k)
    apply(Exists::intro, k)
    exact(Eq::refl(k))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/numbers.airr
```

After `intro(k)`, choose `k` itself. The remaining goal is `k == k`. Try choosing `0` instead. You now need `0 == k`, and `Eq::refl(k)` cannot prove that for an arbitrary `k`. Put `k` back.

## Show that exactly one ticket passes

Suppose at least one ticket passes, and any two that pass must be equal. The last formula in Chapter 2 spells out what “exactly one” means. Find a passing ticket, then prove that every passing ticket equals the one you chose.

`work/unique.airr`

```rust
proof fn exactlyOne<T: Type>(P: fn(T) -> Prop)
    requires some: exists |x: T| P(x)
    requires agree: forall |x: T, y: T| P(x) -> P(y) -> y == x
    ensures exists |x: T| P(x) && forall |y: T| P(y) -> y == x
by {
    apply(Exists::elim, some)
    intro(a, pa)
    apply(Exists::intro, a)
    apply(And::intro)
    exact(pa)
    intro(b, pb)
    exact(agree(a, b, pa, pb))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/unique.airr
airr query goal work/unique.airr:11:5 --json
```

Use `intro(a, pa)` to name the ticket and its evidence in one step. It has the same effect as `intro(a)` followed by `intro(pa)`. The names follow the order of the binders in the goal.

Stop after `exact(pa)` and keep the closing brace. AirR still asks for `forall |y: T| P(y) -> y == a`. You have proved existence. For uniqueness, restore the last two steps. Give `agree` the two tickets first, then the evidence for each in the same order. The result is `b == a`.

Next, [choose a whole set as a witness](04-sets.md) or learn how to [import a proof from Lean](../topics/lean.md#import-a-theorem-from-lean).
