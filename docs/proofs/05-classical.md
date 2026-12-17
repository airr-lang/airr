# When does a proof need classical logic?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#axiom) · Start with [De Morgan's laws](02-connectives.md), [quantifiers](03-quantifiers.md) and [sets](04-sets.md). All examples run offline without Lean.

Suppose the gate did **not** admit every ticket. Can you prove that some ticket failed? This is the direction we left open in Chapter 2 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap2.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)).

The next proofs use classical logic. Add `--proof-axioms=lean-compatible` to an individual check to permit Lean's standard axioms. The report lists the permitted axioms under `allowed` and the actual dependencies under `used`. The two lists can differ.

## Split on a proposition

Excluded middle says that either P holds or its negation does. AirR infers P from the goal.

`work/em.airr`

```rust
proof fn excludedMiddle(P: Prop)
    ensures P || !P
by {
    exact(Classical::em)
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/em.airr
```

Look for `"status":"checked"`. Each example on this page uses `Classical.choice`, `Quot.sound` and `propext` through Lean's proofs of the classical rules.

Try the same file with the strict policy.

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/em.airr
```

Expect `"status":"rejected"`. The `path` field traces a forbidden dependency through `Classical.em`. To keep the proof axiom-free you need evidence that decides the proposition, as in the [conditional proof](02-connectives.md). To check this unrestricted theorem, return to the compatible command above.

## Remove a double negation

To prove P by contradiction, assume its negation and derive `False`. That is precisely what `nn` already does.

`work/dn.airr`

```rust
proof fn doubleNegation(P: Prop)
    ensures !!P -> P
by {
    intro(nn)
    apply(Classical::byContradiction)
    exact(nn)
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/dn.airr
```

After `intro(nn)`, the goal is P. The next step changes it to `!(!P)`. Try deleting that step. The proof of a double negation cannot directly fill the goal P.

## Finish the other De Morgan law

The earlier proof took `P || !P` as a premise. Here we prove that disjunction locally, then use it to settle the only difficult direction. When P holds, Q would give us the forbidden pair. When P fails, we already have the left alternative.

`work/deMorgan.airr`

```rust
proof fn deMorganFull(P: Prop, Q: Prop)
    ensures !(P && Q) <-> !P || !Q
by {
    decide_p: P || !P := Classical::em
    apply(Iff::intro)
    intro(no_pair)
    apply(Or::elim, decide_p)
    intro(p)
    apply(Or::inr)
    intro(q)
    exact(no_pair(And::intro(p, q)))
    intro(no_p)
    exact(Or::inl(no_p))

    intro(missing)
    intro(both)
    apply(Or::elim, missing)
    intro(left)
    exact(left(And::left(both)))
    intro(right)
    exact(right(And::right(both)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/deMorgan.airr
```

The reverse direction needs no case split on the truth of P. The given disjunction itself supplies the two cases.

## Obtain a counterexample

For the forward direction, assume there is no counterexample. To show that every ticket passes, take a ticket a. If a failed, it would be the very counterexample we ruled out.

`work/negall.airr`

```rust
proof fn notAll<T: Type>(P: fn(T) -> Prop)
    ensures !(forall |x: T| P(x)) <-> exists |x: T| !P(x)
by {
    apply(Iff::intro)
    intro(not_all)
    apply(Classical::byContradiction)
    intro(none)
    apply(not_all)
    intro(a)
    apply(Classical::byContradiction)
    intro(bad)
    exact(none(Exists::intro(a, bad)))

    intro(some)
    intro(all)
    apply(Exists::elim, some)
    intro(b)
    intro(fails)
    exact(fails(all(b)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/negall.airr
```

The outer contradiction gives the existential conclusion. The inner contradiction gives `P(a)`. In the reverse direction, open the witness and use it to contradict the universal claim. That half alone has a [strict proof](03-quantifiers.md#refute-a-universal-claim).

This argument proves existence. It supplies no executable search that returns a failing ticket.

## Inspect a classical goal

This optional step needs the `query` feature. Queries read the project's axiom policy. A flag passed to an earlier `airr check` only affects that one check. For a fresh practice directory, put the following settings alongside the examples. They allow Lean's three standard axioms for the whole practice project.

`work/AirR.toml`

```toml
[proof]
axioms = "lean-compatible"
```

```sh
airr query goal work/negall.airr:7:5 --json
```

Look at `results[0].proof_state.goals`. The current goal is `!(!(exists |x: T| !P(x)))`. The two outer negations come from the first use of proof by contradiction. The next step names the assumption that no counterexample exists.

You can still require an axiom-free check with `--proof-axioms=airr-strict`.

## Recover membership from an exclusion

At the end of the book's [Lean introduction](https://djvelleman.github.io/HTPIwL/IntroLean.html), a number belongs to B but is absent from B minus C. Show that it belongs to C. If it were absent from C, the given membership in B would put it in the difference.

`work/simple.airr`

```rust
proof fn Example_3_2_5_simple(B: Set<Nat>, C: Set<Nat>, a: Nat)
    requires h1: member(a, B)
    requires h2: !member(a, diff(B, C))
    ensures member(a, C)
by {
    apply(Classical::byContradiction)
    intro(outside)
    exact(h2(And::intro(h1, outside)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/simple.airr
```

None of the steps uses arithmetic. Replace the numbers with arbitrary elements of U to obtain the general version.

`work/general.airr`

```rust
proof fn Example_3_2_5_simple_general<U: Type>(B: Set<U>, C: Set<U>, a: U)
    requires h1: member(a, B)
    requires h2: !member(a, diff(B, C))
    ensures member(a, C)
by {
    apply(Classical::byContradiction)
    intro(outside)
    exact(h2(And::intro(h1, outside)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/general.airr
```

One more premise gives the variation from [Chapter 3](https://djvelleman.github.io/HTPIwL/Chap3.html). The rule `h3` turns evidence for B into evidence for C. Work backward with `apply(h3)`, then repeat the argument for the difference A minus B.

`work/like.airr`

```rust
proof fn Like_Example_3_2_5<U: Type>(A: Set<U>, B: Set<U>, C: Set<U>, a: U)
    requires h1: member(a, A)
    requires h2: !member(a, diff(A, B))
    requires h3: member(a, B) -> member(a, C)
    ensures member(a, C)
by {
    apply(h3)
    apply(Classical::byContradiction)
    intro(outside)
    exact(h2(And::intro(h1, outside)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/like.airr
```

Next, [prove a set equality and a uniqueness theorem](06-set-equality.md). Their axiom reports omit one of the dependencies used here.
