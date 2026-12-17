# How do I prove that every set in a family is a subset of B?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#predicate) · Start with [predicates and witnesses](03-quantifiers.md). All seven proofs run offline without Lean. The goal queries need the `query` feature.

Imagine a festival with a guest list for each stage. The festival office has a master list `B`. If everyone on any stage list appears on the master list, how can we show that **each stage list** is a subset of `B`?

This is Example 3.3.5 in Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap3.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)). We'll first follow one guest through a pair of subset proofs.

## Use a subset proof

Let `U` be the type of guests. A set of guests has type `Set<U>`. Here a set describes a membership condition. You can reason about it without enumerating any guests. Read `member(x, A)` as “guest x is on list A”. The claim `subset(A, B)` means `forall |x: U| member(x, A) -> member(x, B)`.

`work/chainsets.airr`

```rust
proof fn through<U: Type>(A: Set<U>, B: Set<U>, C: Set<U>)
    requires ab: subset(A, B)
    requires bc: subset(B, C)
    ensures subset(A, C)
by {
    intro(x)
    intro(hx)
    in_b: member(x, B) := ab(x, hx)
    exact(bc(x, in_b))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/chainsets.airr
```

The two introductions give you an arbitrary guest and evidence that the guest is on list A. Give both arguments to `ab`. The resulting proof `in_b` lets you use `bc` for the same guest. Look for `"status":"checked"` and `"used":[]` in the report.

## Rule out one side of a union

The meaning of membership tells you which proof step to use.

| Set | What membership proves | How to use it |
| --- | --- | --- |
| `union(B, C)` | The guest is on B or C. | Use `Or::elim` to consider both cases. |
| `inter(B, C)` | The guest is on B and C. | Use `And::left` and `And::right` to retrieve the two proofs. |
| `diff(B, C)` | The guest is on B and absent from C. | Use `And::right` to obtain a proof of `!member(x, C)`. |

In an earlier example in Chapter 3, everyone on A is on B or C, and nobody on A is on B. Show that everyone on A is on C.

`work/union.airr`

```rust
proof fn onlyRight<U: Type>(A: Set<U>, B: Set<U>, C: Set<U>)
    requires either: subset(A, union(B, C))
    requires outside: forall |x: U| member(x, A) -> !member(x, B)
    ensures subset(A, C)
by {
    intro(x)
    intro(hx)
    apply(Or::elim, either(x, hx))
    intro(in_b)
    exact(False::elim(outside(x, hx, in_b)))
    intro(in_c)
    exact(in_c)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/union.airr
```

In the first case, `outside(x, hx, in_b)` gives a contradiction. In the second, `in_c` proves the goal directly.

## Choose a set as the witness

Write `F: Set<Set<U>>` for the family of stage lists. An element of `F` is a whole list. The union `s_union(F)` contains the guests on at least one of those lists. The power set `powerset(B)` contains every subset of `B`.

Example 3.3.5 asks for `⋃₀ F ⊆ B → F ⊆ 𝒫 B`. Assume the union fits in B. Pick a list A from F. To prove A belongs to the power set of B, take a guest x on A and show that x is on B.

`work/family.airr`

```rust
proof fn Example_3_3_5<U: Type>(B: Set<U>, F: Set<Set<U>>)
    ensures subset(s_union(F), B) -> subset(F, powerset(B))
by {
    intro(h)
    intro(A)
    intro(hA)
    intro(x)
    intro(hx)
    apply(h, x)
    apply(Exists::intro, A)
    exact(And::intro(hA, hx))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/family.airr
airr query trace work/family.airr
```

Read the introductions in pairs after `intro(h)`. The first pair gives a set `A` and proof `hA` that it belongs to `F`. The second gives a guest `x` and proof `hx` that the guest is on `A`. In the trace, follow the last three steps from `member(x, B)` to `no goals`.

| Step | Goal after the step | Why it changes |
| --- | --- | --- |
| `apply(h, x)` | `exists \|A: Set<U>\| member(A, F) && member(x, A)` | To use the bound, show that x belongs to the union. |
| `apply(Exists::intro, A)` | `member(A, F) && member(x, A)` | Choose A as the list that contains x. |
| `exact(And::intro(hA, hx))` | `no goals` | Pair the evidence for the list and the guest. |

Try replacing `A` with `x` in `apply(Exists::intro, A)`. AirR reports `expected Set<U>, got U`. The witness must be a list. Try `B` instead. Its type fits, but now the last step needs `member(B, F)`. The master list need not be a stage list. Restore `A` so that `hA` proves exactly what you need.

## Prove the converse

Suppose each stage list is a subset of B. A guest in the union comes with evidence that some list contains them. Open that evidence to find the list.

`work/converse.airr`

```rust
proof fn cover<U: Type>(B: Set<U>, F: Set<Set<U>>)
    ensures subset(F, powerset(B)) -> subset(s_union(F), B)
by {
    intro(h)
    intro(x)
    intro(in_union)
    apply(Exists::elim, in_union)
    intro(A)
    intro(pair)
    exact(h(A, And::left(pair), x, And::right(pair)))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/converse.airr
```

The left part of `pair` shows that A belongs to F. Applying `h` to A and that evidence gives a proof of `subset(A, B)`. The last two arguments use this proof at x.

## Use the intersection of a family

A guest in `s_inter(F)` is on **every** stage list. To use that fact, supply a list and evidence that it belongs to F.

`work/common.airr`

```rust
proof fn common<U: Type>(F: Set<Set<U>>)
    ensures forall |A: Set<U>| member(A, F) -> subset(s_inter(F), A)
by {
    intro(A)
    intro(hA)
    intro(x)
    intro(hx)
    exact(hx(A, hA))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/common.airr
```

Notice where `A` comes from. The statement says “for every list in F”, so the proof also works when F is empty. No step needs to find a list in an empty family.

## Use the fact that two lists have no common guest

In the book's variation on Example 3.4.1, A is a subset of B and nobody is on both C and D. A guest on A and C must be on B and absent from D. If the guest were on D as well, the guest would witness the very overlap that the premise rules out.

`work/intersection.airr`

```rust
proof fn Like_Example_3_4_1<U: Type>(A: Set<U>, B: Set<U>, C: Set<U>, D: Set<U>)
    requires ab: subset(A, B)
    requires separate: !(exists |c: U| member(c, inter(C, D)))
    ensures subset(inter(A, C), diff(B, D))
by {
    intro(x)
    intro(pair)
    apply(And::intro)
    exact(ab(x, And::left(pair)))
    intro(in_d)
    both: member(x, inter(C, D)) := And::intro(And::right(pair), in_d)
    exact(separate(Exists::intro(x, both)))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/intersection.airr
```

The last line supplies both the guest and the two membership proofs. Giving `separate` just `both` would leave out the witness.

## Move an exclusion through an intersection

Now try the membership step of Example 3.4.5. Does it matter whether we exclude C from B before or after intersecting with A? For each guest, prove the two membership tests are equivalent.

`work/diff.airr`

```rust
proof fn exclude<U: Type>(A: Set<U>, B: Set<U>, C: Set<U>)
    ensures forall |x: U| member(x, inter(A, diff(B, C))) <->
                             member(x, diff(inter(A, B), C))
by {
    intro(x)
    apply(Iff::intro)
    intro(pair)
    in_a: member(x, A) := And::left(pair)
    rest: member(x, diff(B, C)) := And::right(pair)
    apply(And::intro)
    exact(And::intro(in_a, And::left(rest)))
    exact(And::right(rest))

    intro(other)
    both: member(x, inter(A, B)) := And::left(other)
    apply(And::intro)
    exact(And::left(both))
    exact(And::intro(And::right(both), And::right(other)))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/diff.airr
```

In the forward direction, separate the proof into `in_a` and `rest`. Rebuild the pair of memberships, then retrieve the exclusion from `rest`. In the reverse direction, split `both` and pair the evidence for B with the exclusion.

The book asks for equality of the sets. This proof stops at the equivalence for every guest. Turning that equivalence into equality takes a further step called [set extensionality](06-set-equality.md#prove-equality-in-example-345).

Next, [use classical logic](05-classical.md) to finish the two negation laws and recover a missing membership proof.
