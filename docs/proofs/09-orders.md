# When is a minimal element also a least element?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#order) · Start with [relations](08-relations.md). All checks run offline. The optional goal query needs the `query` feature.

Order a collection of sets by inclusion. In the collection consisting of {1} and {2}, both are minimal. Neither is contained in the other, so there is no least element. Add the empty set and it becomes the least element.

We will see which order properties explain this difference. The examples follow Theorems 4.3.4 and 4.4.6 in Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap4.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)).

## Recognize three kinds of relations

Read `R(x, y)` as “x is related to y”. Both inputs have the same type. The associated set of ordered pairs is `extension(R)`.

### Reflexivity

A reflexive relation contains the whole diagonal. The right side below expands inclusion of the diagonal into a rule for every pair p. When its two coordinates agree, we can use reflexivity. Conversely, try the rule on `(x, x)`.

`work/reflRel.airr`

```rust
proof fn Theorem_4_3_4_1<A: Type>(R: fn(A, A) -> Prop)
    ensures (forall |x: A| R(x, x)) <->
        forall |p: (A, A)| p.0 == p.1 -> R(p.0, p.1)
by {
    apply(Iff::intro)
    intro(refl)
    intro(p)
    intro(same)
    rw(same)
    exact(refl(p.1))

    intro(diagonal)
    intro(x)
    exact(diagonal((x, x), Eq::refl(x)))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/reflRel.airr
```

### Symmetry

A symmetric relation agrees with its inverse. For the forward direction, prove set equality by reversing the two coordinates. For the reverse direction, we will need to move an edge between two equal sets. Put the helper and the main proof in the same file.

`work/symmRel.airr`

```rust
proof fn transfer<A: Type>(S: Set<(A, A)>, T: Set<(A, A)>, p: (A, A))
    requires same: S == T
    requires edge: member(p, S)
    ensures member(p, T)
by {
    rw(same.symm())
    exact(edge)
}

proof fn Theorem_4_3_4_2<A: Type>(R: fn(A, A) -> Prop)
    ensures (forall |x: A, y: A| R(x, y) -> R(y, x)) <->
        extension(R) == inv(extension(R))
by {
    apply(Iff::intro)
    intro(symmetric)
    apply(Set::ext)
    intro(p)
    exact(Iff::intro(symmetric(p.0, p.1), symmetric(p.1, p.0)))

    intro(same)
    intro(a)
    intro(b)
    intro(h)
    exact(transfer(A, extension(R), inv(extension(R)), (a, b), same, h))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/symmRel.airr
```

The helper takes the type A as its first argument. In the final line, `same` identifies the two sets, and h provides the edge in the first one. Reading that edge in the inverse gives `R(b, a)`. The helper needs no axioms. The main proof uses `Set::ext`, so its report lists `Quot.sound` and `propext`.

### Transitivity

Transitivity lets us replace two consecutive edges by one. In set language, the composite of the relation with itself must be a subset of the original relation.

`work/transRel.airr`

```rust
proof fn Theorem_4_3_4_3<A: Type>(R: fn(A, A) -> Prop)
    ensures (forall |x: A, y: A, z: A|
        R(x, y) -> R(y, z) -> R(x, z)) <->
        subset(comp(extension(R), extension(R)), extension(R))
by {
    apply(Iff::intro)
    intro(trans)
    intro(p)
    intro(path)
    apply(Exists::elim, path)
    intro(mid)
    intro(edges)
    exact(trans(p.0, mid, p.1, And::left(edges), And::right(edges)))

    intro(shortcut)
    intro(a)
    intro(b)
    intro(c)
    intro(first)
    intro(second)
    apply(shortcut, (a, c))
    apply(Exists::intro, b)
    exact(And::intro(first, second))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/transRel.airr
```

The forward direction opens the intermediate witness. The reverse direction supplies it. We never need to prove that two sets are equal.

## Prove that a least element is unique

For a partial order, read R as “less than or equal to”. The premise `order` groups three rules as `reflexive && (transitive && antisymmetric)`. A least element belongs to B and is below every member of B.

`work/oneLeast.airr`

```rust
proof fn Theorem_4_4_6_1<A: Type>(R: fn(A, A) -> Prop, B: Set<A>, b: A)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    requires least: member(b, B) && forall |x: A| member(x, B) -> R(b, x)
    ensures forall |c: A|
        member(c, B) && (forall |y: A| member(y, B) -> R(c, y)) -> b == c
by {
    intro(c)
    intro(other)
    anti: forall |u: A, v: A|
        R(u, v) -> R(v, u) -> u == v := And::right(And::right(order))
    from_b: forall |t: A| member(t, B) -> R(b, t) := And::right(least)
    from_c: forall |t: A| member(t, B) -> R(c, t) := And::right(other)
    exact(anti(b, c, from_b(c, And::left(other)), from_c(b, And::left(least))))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/oneLeast.airr
airr query goal work/oneLeast.airr:17:5 --json
```

The remaining goal is `b == c`. Antisymmetry needs both comparisons. Since c belongs to B, `from_b` gives `R(b, c)`. Since b belongs to B, `from_c` gives `R(c, b)`. Try exchanging the two membership proofs. Each comparison needs evidence about its own second argument.

## Prove that the least element is the only minimal element

An element is minimal when it belongs to B and no **distinct** member of B is below it. First suppose a is below the least element b. Antisymmetry forces a and b to coincide. Then suppose c is minimal and distinct from b. Now b itself is a witness against minimality of c.

`work/minimal.airr`

```rust
proof fn Theorem_4_4_6_2<A: Type>(R: fn(A, A) -> Prop, B: Set<A>, b: A)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    requires least: member(b, B) && forall |x: A| member(x, B) -> R(b, x)
    ensures (member(b, B) && !(exists |x: A|
        member(x, B) && (R(x, b) && !(x == b)))) &&
        forall |c: A| member(c, B) && !(exists |y: A|
            member(y, B) && (R(y, c) && !(y == c))) -> b == c
by {
    from_b: forall |t: A| member(t, B) -> R(b, t) := And::right(least)
    in_b: member(b, B) := And::left(least)
    apply(And::intro)
    apply(And::intro)
    exact(in_b)
    intro(smaller)
    apply(Exists::elim, smaller)
    intro(a)
    intro(hit)
    anti: forall |u: A, v: A|
        R(u, v) -> R(v, u) -> u == v := And::right(And::right(order))
    before: R(a, b) := And::left(And::right(hit))
    different: !(a == b) := And::right(And::right(hit))
    exact(different(anti(a, b, before, from_b(a, And::left(hit)))))

    intro(c)
    intro(min_c)
    apply(Classical::byContradiction)
    intro(distinct)
    none: !(exists |z: A| member(z, B) && (R(z, c) && !(z == c))) := And::right(min_c)
    apply(none)
    apply(Exists::intro, b)
    exact(And::intro(in_b, And::intro(from_b(c, And::left(min_c)), distinct)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/minimal.airr
```

The second argument uses proof by contradiction to obtain equality. The report lists `Classical.choice`, `Quot.sound` and `propext`. The first argument uses the order axioms given as premises.

## Use comparability in a total order

A total order adds a comparison for every pair. Compare the minimal element b with an arbitrary member y. The forward case immediately gives the result. In the other case, `R(y, b)`, assuming that `R(b, y)` fails makes y a distinct predecessor. If y equalled b, reflexivity would contradict that assumption.

`work/total.airr`

```rust
proof fn Theorem_4_4_6_3<A: Type>(R: fn(A, A) -> Prop, B: Set<A>, b: A)
    requires total: ((forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)) &&
        forall |x: A, y: A| R(x, y) || R(y, x)
    requires minimal: member(b, B) && !(exists |x: A|
        member(x, B) && (R(x, b) && !(x == b)))
    ensures member(b, B) && forall |x: A| member(x, B) -> R(b, x)
by {
    apply(And::intro)
    exact(And::left(minimal))
    intro(y)
    intro(in_y)
    compare: forall |u: A, v: A| R(u, v) || R(v, u) := And::right(total)
    apply(Or::elim, compare(b, y))
    intro(forward)
    exact(forward)
    intro(back)
    apply(Classical::byContradiction)
    intro(no)
    none: !(exists |t: A| member(t, B) && (R(t, b) && !(t == b))) := And::right(minimal)
    apply(none)
    apply(Exists::intro, y)
    apply(And::intro)
    exact(in_y)
    apply(And::intro)
    exact(back)
    intro(same)
    apply(no)
    rw(same)
    refl: forall |z: A| R(z, z) := And::left(And::left(total))
    exact(refl(b))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/total.airr
```

The last two proofs use classical logic. Dropping the comparison premise would let the two singleton sets from the opening example back in.

Next, [build a partition from an equivalence relation](10-partitions.md).
