# How do I reverse and compose relations?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#relation) · Start with [witnesses](03-quantifiers.md) and [set equality](06-set-equality.md). The proofs run offline. The optional goal queries need the `query` feature.

Imagine a list R of flights from airports in A to airports in B. Each entry is an ordered pair. A second list S takes us from B to C. How can we prove that someone can reach C from A? Which flights do we need for a return trip?

These examples follow sections 4.1–4.3 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap4.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)). We will prove all five parts of Theorem 4.2.5.

## Read the two coordinates

Declare each type separately. For a pair `p: (A, B)`, `p.0` has type A and `p.1` has type B. AirR numbers fields from zero. The book's Lean projections are `p.1` and `p.2`, respectively.

`work/pairEta.airr`

```rust
proof fn coordinates<A: Type, B: Type>(p: (A, B))
    ensures (p.0, p.1) == p
by {
    exact(Eq::refl(p))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/pairEta.airr
```

Reflexivity works because pairing the two projections reconstructs p. Swapping them would give a value of type `(B, A)`.

## Give a flight as a witness

A relation from A to B has type `Set<(A, B)>`. A flight from a to b proves that this set has an element.

`work/givePair.airr`

```rust
proof fn givePair<A: Type, B: Type>(R: Set<(A, B)>, a: A, b: B)
    requires edge: member((a, b), R)
    ensures exists |p: (A, B)| member(p, R)
by {
    apply(Exists::intro, (a, b))
    exact(edge)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/givePair.airr
airr query goal work/givePair.airr:5:5 --json
```

The goal is `exists |p: (A, B)| member(p, R)`. The parentheses around `(a, b)` give the constructor a single witness. Try `(b, a)`. The types of the coordinates no longer match. Restore the original order.

## Reverse one flight

`inv(R)` contains the pair `(b, a)` exactly when R contains `(a, b)`. This operation describes a reversed relation, even if an airline only sells one-way tickets.

`work/swapEdge.airr`

```rust
proof fn swapEdge<A: Type, B: Type>(R: Set<(A, B)>, p: (A, B))
    requires edge: member(p, R)
    ensures member((p.1, p.0), inv(R))
by {
    exact(edge)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/swapEdge.airr
```

## Reverse twice and find the endpoints

The domain `dom(R)` is the set of departure airports with at least one outgoing flight. The range `ran(R)` is the set of arrival airports with at least one incoming flight. Read the first three parts of Theorem 4.2.5 by following the coordinates.

`work/inverse.airr`

```rust
proof fn Theorem_4_2_5_1<A: Type, B: Type>(R: Set<(A, B)>)
    ensures inv(inv(R)) == R
by {
    exact(Eq::refl(R))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/inverse.airr
```

Reversing twice puts each coordinate back in its original place. For the next two parts, the existential witness stays the same. A flight arriving at b becomes a reversed flight departing from b.

`work/domain.airr`

```rust
proof fn Theorem_4_2_5_2<A: Type, B: Type>(R: Set<(A, B)>)
    ensures dom(inv(R)) == ran(R)
by {
    exact(Eq::refl(ran(R)))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/domain.airr
```

`work/range.airr`

```rust
proof fn Theorem_4_2_5_3<A: Type, B: Type>(R: Set<(A, B)>)
    ensures ran(inv(R)) == dom(R)
by {
    exact(Eq::refl(dom(R)))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/range.airr
```

The three reports show `"used":[]`. Unfolding the definitions suffices for reflexivity.

## Find a connecting airport

Read `comp(S, R)` from right to left. Follow R first, then S. The arrival type of R must match the departure type of S.

`work/compose.airr`

```rust
proof fn compose<A: Type, B: Type, C: Type>(R: Set<(A, B)>, S: Set<(B, C)>, a: A, b: B, c: C)
    requires first: member((a, b), R)
    requires second: member((b, c), S)
    ensures member((a, c), comp(S, R))
by {
    apply(Exists::intro, b)
    exact(And::intro(first, second))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/compose.airr
airr query goal work/compose.airr:6:5 --json
```

The goal before choosing b is `exists |x: B| member((a, x), R) && member((x, c), S)`. Both flights must use **the same** airport x. Two unrelated flights, even one from a and another to c, would not establish this route.

## Regroup three flights

Part 4 says that the grouping of a route makes no difference to its endpoints. Apply set extensionality, then take an arbitrary pair p of endpoints. On the left the outer witness is c and the inner witness is b. On the right we need b first, then c.

`work/assoc.airr`

```rust
proof fn Theorem_4_2_5_4<A: Type, B: Type, C: Type, D: Type>(
    R: Set<(A, B)>, S: Set<(B, C)>, T: Set<(C, D)>)
    ensures comp(T, comp(S, R)) == comp(comp(T, S), R)
by {
    apply(Set::ext)
    intro(p)
    apply(Iff::intro)
    intro(left)
    apply(Exists::elim, left)
    intro(c)
    intro(end)
    apply(Exists::elim, And::left(end))
    intro(b)
    intro(start)
    apply(Exists::intro, b)
    apply(And::intro)
    exact(And::left(start))
    apply(Exists::intro, c)
    exact(And::intro(And::right(start), And::right(end)))

    intro(right)
    apply(Exists::elim, right)
    intro(u)
    intro(head)
    apply(Exists::elim, And::right(head))
    intro(v)
    intro(tail)
    apply(Exists::intro, v)
    apply(And::intro)
    apply(Exists::intro, u)
    exact(And::intro(And::left(head), And::left(tail)))
    exact(And::right(tail))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/assoc.airr
```

The first direction unpacks a flight to c via b, followed by a flight to the final destination. It repacks the same three flights as one flight to b followed by a connection via c. The reverse direction names its intermediate airports u and v. Both directions keep the order of the flights.

## Reverse a connection

For part 5, a trip from a to c via b gives a reversed trip from c to a via the same b. Exchange the two membership proofs.

`work/flipcomp.airr`

```rust
proof fn Theorem_4_2_5_5<A: Type, B: Type, C: Type>(R: Set<(A, B)>, S: Set<(B, C)>)
    ensures inv(comp(S, R)) == comp(inv(R), inv(S))
by {
    apply(Set::ext)
    intro(p)
    apply(Iff::intro)
    intro(left)
    apply(Exists::elim, left)
    intro(b)
    intro(path)
    apply(Exists::intro, b)
    exact(And::intro(And::right(path), And::left(path)))

    intro(right)
    apply(Exists::elim, right)
    intro(mid)
    intro(back)
    apply(Exists::intro, mid)
    exact(And::intro(And::right(back), And::left(back)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/flipcomp.airr
```

Parts 4 and 5 use `Set::ext`. Their reports show `Quot.sound` and `propext`.

## Express the same relationship with a predicate

Section 4.3 also lets R be a binary predicate. Here `R(a, b)` is a proposition. A rule covering all pairs can be applied to the two coordinates of p.

`work/project.airr`

```rust
proof fn project<A: Type, B: Type>(R: fn(A, B) -> Prop, p: (A, B))
    requires h: forall |x: A, y: B| R(x, y)
    ensures R(p.0, p.1)
by {
    exact(h(p.0, p.1))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/project.airr
airr query goal work/project.airr:5:5 --json
```

The query shows `R(p.0, p.1)`. The type of R is `fn(A, B) -> Prop`. To use the set operations above, form `extension(R)`, the set of pairs that satisfy R.

`work/extension.airr`

```rust
proof fn ext_def<A: Type, B: Type>(R: fn(A, B) -> Prop, a: A, b: B)
    ensures member((a, b), extension(R)) <-> R(a, b)
by {
    apply(Iff::intro)
    intro(edge)
    exact(edge)
    intro(related)
    exact(related)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/extension.airr
```

In each direction the given evidence already proves the goal. The set description and the predicate give us two ways of asking the same question about a particular flight.

Next, [distinguish least and minimal elements](09-orders.md).
