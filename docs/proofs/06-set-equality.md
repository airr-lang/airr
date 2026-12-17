# How do I turn membership proofs into a set equality?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#equality-and-extensionality) · Start with [sets](04-sets.md) and [classical logic](05-classical.md). These examples follow sections 3.4–3.6 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap3.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)).

Two guest lists contain exactly the same people. How do you prove that the lists are equal as sets? **Set extensionality** turns a proof of equivalent memberships for every guest into a proof of equality.

| Example | Rule used | Axioms in the report |
| --- | --- | --- |
| 3.4.5, both union rules and 3.6.2 | `Set::ext` | `Quot.sound`, `propext` |
| 3.5.2 and exercise 3.4.6 | `Classical::em`, also `Set::ext` for the exercise | `Classical.choice`, `Quot.sound`, `propext` |
| 3.6.4 | Witnesses and equality rewriting | None |

All seven examples run offline without Lean.

## Prove equality in Example 3.4.5

Consider `A ∩ (B ∖ C) = (A ∩ B) ∖ C`. The first step changes the goal into the [pointwise equivalence](04-sets.md#move-an-exclusion-through-an-intersection) we proved earlier. The rest of the proof can be reused unchanged.

`work/ext.airr`

```rust
proof fn Example_3_4_5<U: Type>(A: Set<U>, B: Set<U>, C: Set<U>)
    ensures inter(A, diff(B, C)) == diff(inter(A, B), C)
by {
    apply(Set::ext)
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
airr check --offline --proof-axioms=lean-compatible --proof-report work/ext.airr
```

Try deleting `apply(Set::ext)`. The next `intro(x)` fails because the goal is an equality. Restore the step to obtain a universal claim about membership. In the report, follow the path from `Set.ext` through `funext` to `Quot.sound`.

## Choose a useful case split in Example 3.5.2

Take a guest x on A who is absent from B minus C. We need to put x on A minus B or on C. Ask whether x is on C. A positive answer settles the right alternative immediately.

`work/cases.airr`

```rust
proof fn Example_3_5_2<U: Type>(A: Set<U>, B: Set<U>, C: Set<U>)
    ensures subset(diff(A, diff(B, C)), union(diff(A, B), C))
by {
    intro(x)
    intro(h)
    split_c: member(x, C) || !member(x, C) := Classical::em
    apply(Or::elim, split_c)
    intro(in_c)
    exact(Or::inr(in_c))

    intro(out_c)
    apply(Or::inl)
    apply(And::intro)
    exact(And::left(h))
    intro(in_b)
    outside: !member(x, diff(B, C)) := And::right(h)
    exact(outside(And::intro(in_b, out_c)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/cases.airr
```

In the other case we know `out_c`. If x were on B, the pair `And::intro(in_b, out_c)` would put x in B minus C. That contradicts `outside`. We can therefore keep x on A minus B.

## Distribute an exclusion over an intersection

Exercise 3.4.6 combines both techniques. For the forward direction, assume x belongs to A but cannot belong to both B and C. If x belongs to B, exclude C. Otherwise exclude B. This is the [second De Morgan law](05-classical.md#finish-the-other-de-morgan-law) applied to memberships.

`work/excludeBoth.airr`

```rust
proof fn Exercise_3_4_6<U: Type>(A: Set<U>, B: Set<U>, C: Set<U>)
    ensures diff(A, inter(B, C)) == union(diff(A, B), diff(A, C))
by {
    apply(Set::ext)
    intro(x)
    apply(Iff::intro)
    intro(left)
    in_a: member(x, A) := And::left(left)
    outside: !member(x, inter(B, C)) := And::right(left)
    decide: member(x, B) || !member(x, B) := Classical::em
    apply(Or::elim, decide)
    intro(in_b)
    apply(Or::inr)
    apply(And::intro)
    exact(in_a)
    intro(in_c)
    exact(outside(And::intro(in_b, in_c)))
    intro(out_b)
    exact(Or::inl(And::intro(in_a, out_b)))

    intro(right)
    apply(Or::elim, right)
    intro(ab)
    apply(And::intro)
    exact(And::left(ab))
    intro(pair)
    no_b: !member(x, B) := And::right(ab)
    exact(no_b(And::left(pair)))
    intro(ac)
    apply(And::intro)
    exact(And::left(ac))
    intro(both)
    no_c: !member(x, C) := And::right(ac)
    exact(no_c(And::right(both)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/excludeBoth.airr
```

In the reverse direction, either exclusion contradicts the pair. We can use the disjunction we already have. Only the forward direction calls `Classical::em`.

## Exchange the two sets in a union

For each guest, reverse the alternatives. In the first half, evidence for X moves from the left to the right. In the second half, evidence for Y makes the same move.

`work/commute.airr`

```rust
proof fn union_comm<U: Type>(X: Set<U>, Y: Set<U>)
    ensures union(X, Y) == union(Y, X)
by {
    apply(Set::ext)
    intro(x)
    apply(Iff::intro)
    intro(xy)
    apply(Or::elim, xy)
    intro(hx)
    exact(Or::inr(hx))
    intro(hy)
    exact(Or::inl(hy))

    intro(yx)
    apply(Or::elim, yx)
    intro(in_y)
    exact(Or::inr(in_y))
    intro(in_x)
    exact(Or::inl(in_x))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/commute.airr
```

The proof uses `Set::ext`. Both case splits use existing evidence, so the report omits `Classical.choice`.

## Find a set that leaves every union unchanged

The empty set has no members. AirR expands membership in `Set::empty` to `False`. The two cases of membership in `∅ ∪ B` are therefore a contradiction and a proof of membership in B.

`work/empty.airr`

```rust
proof fn empty_union<U: Type>(B: Set<U>)
    ensures union(Set::empty, B) == B
by {
    apply(Set::ext)
    intro(x)
    apply(Iff::intro)
    intro(either)
    apply(Or::elim, either)
    intro(absurd)
    exact(False::elim(absurd))
    intro(in_b)
    exact(in_b)
    intro(h)
    exact(Or::inr(h))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/empty.airr
```

For the reverse implication, a member of B belongs to the union by its right alternative.

## Prove uniqueness in Example 3.6.2

The question asks for exactly one set A such that **for every B**, `A ∪ B = B`. Expand unique existence as in [the ticket example](03-quantifiers.md#show-that-exactly-one-ticket-passes). Choose the empty set and prove the property. Then assume C also has the property and prove C equals the chosen witness.

`work/identity.airr`

```rust
proof fn Example_3_6_2<U: Type>()
    ensures exists |A: Set<U>|
        (forall |B: Set<U>| union(A, B) == B) &&
        forall |C: Set<U>| (forall |D: Set<U>| union(C, D) == D) -> C == A
by {
    apply(Exists::intro, Set::empty)
    apply(And::intro)
    intro(B)
    apply(Set::ext)
    intro(x)
    apply(Iff::intro)
    intro(either)
    apply(Or::elim, either)
    intro(absurd)
    exact(False::elim(absurd))
    intro(in_b)
    exact(in_b)
    intro(h)
    exact(Or::inr(h))

    intro(C)
    intro(identity)
    rw(identity(Set::empty).symm())
    apply(Set::ext)
    intro(y)
    apply(Iff::intro)
    intro(hy)
    exact(Or::inl(hy))
    intro(pair)
    apply(Or::elim, pair)
    intro(in_c)
    exact(in_c)
    intro(impossible)
    exact(False::elim(impossible))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/identity.airr
```

With the [practice project settings](05-classical.md#inspect-a-classical-goal) and the `query` feature, inspect the first use of extensionality.

```sh
airr query goal work/identity.airr:10:5 --json
```

The goal is `forall |x: U| False || member(x, B) <-> member(x, B)`. The empty set contributed the `False` alternative.

The key to uniqueness is the choice of input to `identity`. At the empty set, it gives `C ∪ ∅ = ∅`. Use the equality backward to change the goal from `C = ∅` to `C = C ∪ ∅`. The remaining membership proof has the impossible case on the right.

Try removing `.symm()` from line 23. The left side of the rule, `C ∪ ∅`, does not occur in the goal. Restore the reverse direction.

## Use uniqueness in Example 3.6.4

Now A has exactly one member. Both B and C meet A. Prove that B and C meet each other. We can do this under the strict policy. We only need equalities between individual guests, and the uniqueness hypothesis gives them to us.

`work/overlap.airr`

```rust
proof fn Example_3_6_4<U: Type>(A: Set<U>, B: Set<U>, C: Set<U>)
    requires ab: exists |x: U| member(x, inter(A, B))
    requires ac: exists |x: U| member(x, inter(A, C))
    requires single: exists |a: U| member(a, A) &&
        forall |y: U| member(y, A) -> y == a
    ensures exists |z: U| member(z, inter(B, C))
by {
    apply(Exists::elim, single)
    intro(a)
    intro(one)
    unique: forall |y: U| member(y, A) -> y == a := And::right(one)
    apply(Exists::intro, a)
    apply(And::intro)
    apply(Exists::elim, ab)
    intro(b)
    intro(pair_b)
    rw(unique(b, And::left(pair_b)).symm())
    exact(And::right(pair_b))

    apply(Exists::elim, ac)
    intro(c)
    intro(pair_c)
    rw(unique(c, And::left(pair_c)).symm())
    exact(And::right(pair_c))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/overlap.airr
```

Choose the unique member a as the witness for the intersection. To show it belongs to B, open the witness b for A intersected with B. Uniqueness gives `b == a`. Rewrite backward to use the evidence that b belongs to B. The second branch does the same for C with a fresh witness c.

In the last report, check that `used` is empty. The proof never needs to decide an arbitrary proposition or turn a membership test into a set equality.

Next, [combine two divisibility witnesses](07-divisibility.md) and rewrite a product.
