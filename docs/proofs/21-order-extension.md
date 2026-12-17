# How can we make one element comparable with every other element?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#order) · Review [partial orders](09-orders.md). The check runs offline. The optional query uses the [practice project settings](05-classical.md#inspect-a-classical-goal).

Section 6.2 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) asks how to extend a partial order. Start with one chosen element b. Keep every old comparison. Also put each element at or below b before every element outside that group.

For example, order the numbers 1, 2, 3 and 6 by divisibility. With b = 2, the first group contains 1 and 2. The second contains 3 and 6. We gain the comparison from 2 to 3 while preserving all old comparisons.

## Check the new relation

Read `R(x, y) || (R(x, b) && !R(y, b))` as “an old comparison or a step from the first group to the second”. The book calls this relation `extendPO R b`. The statements below spell it out.

* Reflexivity follows from an old comparison.
* For transitivity, two old comparisons compose. If the second step crosses groups, its starting point is at or below b, so any earlier point is too. If the first step crosses groups, the second cannot bring us back.
* For antisymmetry, a comparison in each direction must use two old comparisons. Crossing groups in either direction would prevent the return trip.

The fourth declaration collects those three facts. The fifth checks that every old comparison remains valid. The last compares b with any x by deciding whether x is already at or below b.

`work/extend.airr`

```rust
proof fn extendPO_is_ref<A: Type>(R: fn(A, A) -> Prop, b: A)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    ensures forall |x: A| R(x, x) || (R(x, b) && !R(x, b))
by {
    intro(x)
    exact(Or::inl(And::left(order, x)))
}

proof fn extendPO_is_trans<A: Type>(R: fn(A, A) -> Prop, b: A)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    ensures forall |x: A, y: A, z: A|
        R(x, y) || (R(x, b) && !R(y, b)) ->
        R(y, z) || (R(y, b) && !R(z, b)) ->
            R(x, z) || (R(x, b) && !R(z, b))
by {
    intro(x)
    intro(y)
    intro(z)
    intro(first)
    intro(second)
    trans: forall |i: A, j: A, k: A|
        R(i, j) -> R(j, k) -> R(i, k) := And::left(And::right(order))
    apply(Or::elim, first)
    intro(xy)
    apply(Or::elim, second)
    intro(yz)
    exact(Or::inl(trans(x, y, z, xy, yz)))
    intro(cross)
    exact(Or::inr(And::intro(trans(x, y, b, xy, And::left(cross)), And::right(cross))))
    intro(jump)
    apply(Or::inr)
    apply(And::intro)
    exact(And::left(jump))
    intro(zb)
    outside: !R(y, b) := And::right(jump)
    apply(outside)
    apply(Or::elim, second)
    intro(edge)
    exact(trans(y, z, b, edge, zb))
    intro(link)
    exact(And::left(link))
}

proof fn extendPO_is_antisymm<A: Type>(R: fn(A, A) -> Prop, b: A)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    ensures forall |x: A, y: A|
        R(x, y) || (R(x, b) && !R(y, b)) ->
        R(y, x) || (R(y, b) && !R(x, b)) -> x == y
by {
    intro(x)
    intro(y)
    intro(first)
    intro(second)
    trans: forall |i: A, j: A, k: A|
        R(i, j) -> R(j, k) -> R(i, k) := And::left(And::right(order))
    apply(Or::elim, first)
    intro(xy)
    apply(Or::elim, second)
    intro(yx)
    exact(And::right(And::right(order), x, y, xy, yx))
    intro(back)
    apply(False::elim)
    exact(And::right(back, trans(x, y, b, xy, And::left(back))))
    intro(jump)
    apply(False::elim)
    outside: !R(y, b) := And::right(jump)
    apply(outside)
    apply(Or::elim, second)
    intro(edge)
    exact(trans(y, x, b, edge, And::left(jump)))
    intro(link)
    exact(And::left(link))
}

proof fn extendPO_is_po<A: Type>(R: fn(A, A) -> Prop, b: A)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    ensures (forall |x: A| R(x, x) || (R(x, b) && !R(x, b))) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) || (R(x, b) && !R(y, b)) ->
            R(y, z) || (R(y, b) && !R(z, b)) ->
                R(x, z) || (R(x, b) && !R(z, b))) &&
         forall |x: A, y: A|
            R(x, y) || (R(x, b) && !R(y, b)) ->
            R(y, x) || (R(y, b) && !R(x, b)) -> x == y)
by {
    exact(And::intro(extendPO_is_ref(A, R, b, order),
        And::intro(extendPO_is_trans(A, R, b, order), extendPO_is_antisymm(A, R, b, order))))
}

proof fn extendPO_extends<A: Type>(R: fn(A, A) -> Prop, b: A, x: A, y: A)
    ensures R(x, y) -> R(x, y) || (R(x, b) && !R(y, b))
by {
    intro(old)
    exact(Or::inl(old))
}

proof fn extendPO_all_comp<A: Type>(R: fn(A, A) -> Prop, b: A)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    ensures forall |x: A| (R(b, x) || (R(b, b) && !R(x, b))) ||
        (R(x, b) || (R(x, b) && !R(b, b)))
by {
    intro(x)
    split: R(x, b) || !R(x, b) := Classical::em
    apply(Or::elim, split)
    intro(below)
    exact(Or::inr(Or::inl(below)))
    intro(outside)
    exact(Or::inl(Or::inr(And::intro(And::left(order, b), outside))))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/extend.airr
airr query goal work/extend.airr:47:5 --json
```

At line 47 the goal is `R(y, b)`. Follow `edge: R(y, z)` with `zb: R(z, b)`. Try reversing these two proofs in the call to `trans`. AirR asks for `R(y, z)` first. Restore `edge, zb` to match the path.

The first five declarations use no axioms. The last uses excluded middle and reports `Classical.choice`, `Quot.sound` and `propext`.

These six lemmas handle one chosen point. Exercise 6.2.2 also asks us to construct a relation for an arbitrary finite set of points. [Construct the relation by induction](22-relation-witnesses.md) on the next page.
