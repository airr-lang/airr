# When does a function undo another?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#bijection) · Review [graphs and function equality](11-functions.md). Checks run offline. The optional queries use strict proofs.

For `f: fn(A) -> B` and `g: fn(B) -> A`, there are two round trips.

| Equation | Start with | What it tells you about f |
| --- | --- | --- |
| `comp(g, f) == Function::id(A)` | An input a | You can recover a from its output, so f is injective |
| `comp(f, g) == Function::id(B)` | An output b | You can produce b from g(b), so f is surjective |

We will prove both claims, connect them to reversing a graph, then construct the smallest set closed under a function. These are selected results from sections 5.3 and 5.4 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap5.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)).

## Find the unique input of a bijection

A key step in Theorem 5.3.1 is to show that the reversed graph assigns exactly one value to each b. Surjectivity supplies a. Injectivity proves uniqueness.

`work/reverseUnique.airr`

```rust
proof fn reverseUnique<A: Type, B: Type>(f: fn(A) -> B)
    requires injective: forall |u: A, v: A| f(u) == f(v) -> u == v
    requires onto: forall |y: B| exists |x: A| f(x) == y
    ensures forall |b: B| exists |a: A| member((b, a), inv(graph(f))) &&
        forall |c: A| member((b, c), inv(graph(f))) -> c == a
by {
    intro(b)
    apply(Exists::elim, onto(b))
    intro(a)
    intro(hit)
    apply(Exists::intro, a)
    apply(And::intro)
    exact(hit)
    intro(c)
    intro(edge)
    exact(injective(c, a, Eq::trans(edge, Eq::symm(hit))))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/reverseUnique.airr
```

This proves a separate existence and uniqueness claim for each b. The book goes on to package these values into one inverse function. For the next proofs, g is given as a parameter.

## Read an equation at a point

In Theorem 5.3.3(2), the right inverse supplies both a witness and a proof. Use `congrFun(undo, b)` to evaluate the equation between functions at b.

`work/rightInverse.airr`

```rust
proof fn Theorem_5_3_3_2<A: Type, B: Type>(f: fn(A) -> B, g: fn(B) -> A)
    requires undo: comp(f, g) == Function::id(B)
    ensures forall |b: B| exists |a: A| f(a) == b
by {
    intro(b)
    apply(Exists::intro, g(b))
    exact(congrFun(undo, b))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/rightInverse.airr
airr query goal work/rightInverse.airr:7:5 --json
```

The remaining goal is `f(g(b)) == b`. Try `exact(undo)`. That gives equality of two functions. Restore `congrFun` to obtain equality of their values.

For Theorem 5.3.3(1), rewrite a and b backwards to `g(f(a))` and `g(f(b))`. The hypothesis `same` now makes the two sides identical.

`work/leftInverse.airr`

```rust
proof fn Theorem_5_3_3_1<A: Type, B: Type>(f: fn(A) -> B, g: fn(B) -> A)
    requires undo: comp(g, f) == Function::id(A)
    ensures forall |a: A, b: A| f(a) == f(b) -> a == b
by {
    intro(a)
    intro(b)
    intro(same)
    rw(congrFun(undo, a).symm(), congrFun(undo, b).symm(), same)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/leftInverse.airr
```

## Reverse a graph

Theorem 5.3.2 starts from a single set equality. In its first part the edge `(f(a), a)` belongs to the reversed graph because `f(a) == f(a)`. Moving it into the graph of g gives `g(f(a)) == a`. The second part moves an edge the other way. Keep the helper and both proofs together.

`work/backward.airr`

```rust
proof fn moveEdge<A: Type, B: Type>(X: Set<(A, B)>, Y: Set<(A, B)>, p: (A, B))
    requires same: X == Y
    requires hit: member(p, Y)
    ensures member(p, X)
by {
    rw(same)
    exact(hit)
}

proof fn Theorem_5_3_2_1<A: Type, B: Type>(f: fn(A) -> B, g: fn(B) -> A)
    requires reverse: graph(g) == inv(graph(f))
    ensures comp(g, f) == Function::id(A)
by {
    apply(funext)
    intro(a)
    exact(moveEdge(B, A, graph(g), inv(graph(f)), (f(a), a), reverse, Eq::refl(f(a))))
}

proof fn Theorem_5_3_2_2<A: Type, B: Type>(f: fn(A) -> B, g: fn(B) -> A)
    requires reverse: graph(g) == inv(graph(f))
    ensures comp(f, g) == Function::id(B)
by {
    apply(funext)
    intro(b)
    exact(moveEdge(B, A, inv(graph(f)), graph(g), (b, g(b)), Eq::symm(reverse), Eq::refl(g(b))))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/backward.airr
```

The helper uses no axioms. Each round trip uses `funext`, so its report lists `Quot.sound`.

For the converse, Theorem 5.3.5, pick a pair p of type `(B, A)`. The forward implication starts with `g(p.0) == p.1`. Replacing the second coordinate turns the goal into the round trip from B. Use the other round trip for the reverse implication.

`work/twoSided.airr`

```rust
proof fn Theorem_5_3_5<A: Type, B: Type>(f: fn(A) -> B, g: fn(B) -> A)
    requires left: comp(g, f) == Function::id(A)
    requires right: comp(f, g) == Function::id(B)
    ensures graph(g) == inv(graph(f))
by {
    apply(Set::ext)
    intro(p)
    apply(Iff::intro)
    intro(forward)
    rw(forward.symm())
    exact(congrFun(right, p.0))
    intro(back)
    rw(back.symm())
    exact(congrFun(left, p.1))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/twoSided.airr
```

Here set extensionality uses both `Quot.sound` and `propext`.

## Build a closure by intersection

Suppose B is a set of starting points and we can repeat a step f. Theorem 5.4.5 asks for the smallest set containing B that stays closed under this step. The family `closed_supersets(f, B)` contains every set D satisfying the two conditions inside the last implication. Take the intersection of that family.

`work/closure.airr`

```rust
proof fn Theorem_5_4_5<A: Type>(f: fn(A) -> A, B: Set<A>)
    ensures exists |C: Set<A>|
        (subset(B, C) && forall |x: A| member(x, C) -> member(f(x), C)) &&
        forall |D: Set<A>|
            subset(B, D) && (forall |y: A| member(y, D) -> member(f(y), D)) ->
            subset(C, D)
by {
    apply(Exists::intro, s_inter(closed_supersets(f, B)))
    apply(And::intro)
    apply(And::intro)
    intro(a)
    intro(start)
    intro(E)
    intro(candidate)
    includes: subset(B, E) := And::left(candidate)
    exact(includes(a, start))

    intro(t)
    intro(common)
    intro(F)
    intro(valid)
    closed: forall |v: A| member(v, F) -> member(f(v), F) := And::right(valid)
    exact(closed(t, common(F, valid)))

    intro(D)
    intro(eligible)
    intro(z)
    intro(every)
    exact(every(D, eligible))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/closure.airr
airr query goal work/closure.airr:15:5 --json
```

The first goal at the query position is `member(a, E)`. Use the first half of `candidate` to move from B to E. Next prove closure in each candidate F by applying its closure rule to `common(F, valid)`. Finally, any point in the intersection belongs to D as soon as we supply `eligible`.

Next, [see what happens to intersections and differences under a function](13-images.md).
