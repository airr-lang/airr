# Which set should the induction hypothesis cover?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#order) · Review [minimal elements](09-orders.md) and [induction](15-induction.md). The check runs offline. The optional query uses the [practice project settings](05-classical.md#inspect-a-classical-goal).

Example 6.2.1 in Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) asks us to find a minimal element of a nonempty finite set under a partial order. Think of jobs ordered by prerequisites. A minimal job has no other prerequisite among the jobs that remain.

## State what counting gives us

The book supplies counting facts in section 6.2 and proves them later in section 8.1½. Here we prove the two order lemmas and a **conditional version** of the induction argument. We take a predicate `count(S, n)` and three explicit assumptions. We [prove these laws](19-counting.md) and [apply them to the original statement](20-finite-orders.md) after introducing [subtypes](18-subtypes.md).

| Assumption | What it lets us do |
| --- | --- |
| `one` | Write a set of size one as `singleton(d)` |
| `pick` | Find a member of any set of positive size |
| `remove` | Remove a member and decrease the count by one |

Index the proof by n and consider sets of size n + 1. This starts the base case at size one.

## Remove one element, then put it back

Remove b from B. Suppose c is minimal in the smaller set. What happens when we put b back?

* If `R(b, c)`, choose b. Any distinct predecessor of b would still be in the smaller set. Transitivity makes it a predecessor of c. Antisymmetry rules out its being c.
* If `!R(b, c)`, keep c. A distinct predecessor of c in B could only be the element we just returned, which the premise rules out.

The first two declarations prove these cases separately. The last uses them in the successor branch. Keep all three in one file.

`work/finite.airr`

```rust
proof fn Lemma_6_2_1_1<A: Type>(R: fn(A, A) -> Prop, B: Set<A>, b: A, c: A)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    requires inside: member(b, B)
    requires minimal: member(c, diff(B, singleton(b))) &&
        !(exists |x: A| member(x, diff(B, singleton(b))) && (R(x, c) && !(x == c)))
    requires link: R(b, c)
    ensures member(b, B) && !(exists |x: A| member(x, B) && (R(x, b) && !(x == b)))
by {
    apply(And::intro)
    exact(inside)
    intro(bad)
    apply(Exists::elim, bad)
    intro(x)
    intro(hit)
    none: !(exists |t: A| member(t, diff(B, singleton(b))) && (R(t, c) && !(t == c))) :=
        And::right(minimal)
    apply(none)
    apply(Exists::intro, x)
    apply(And::intro)
    apply(And::intro)
    exact(And::left(hit))
    exact(And::right(And::right(hit)))
    apply(And::intro)
    xb: R(x, b) := And::left(And::right(hit))
    exact(And::left(And::right(order), x, b, c, xb, link))
    intro(same)
    distinct: !(x == b) := And::right(And::right(hit))
    apply(distinct)
    apply(And::right, And::right(order), x, b, And::left(And::right(hit)))
    rw(same)
    exact(link)
}

proof fn Lemma_6_2_1_2<A: Type>(R: fn(A, A) -> Prop, B: Set<A>, b: A, c: A)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    requires inside: member(b, B)
    requires minimal: member(c, diff(B, singleton(b))) &&
        !(exists |x: A| member(x, diff(B, singleton(b))) && (R(x, c) && !(x == c)))
    requires missing: !R(b, c)
    ensures member(c, B) && !(exists |x: A| member(x, B) && (R(x, c) && !(x == c)))
by {
    apply(And::intro)
    exact(And::left(And::left(minimal)))
    intro(bad)
    apply(Exists::elim, bad)
    intro(x)
    intro(hit)
    none: !(exists |t: A| member(t, diff(B, singleton(b))) && (R(t, c) && !(t == c))) :=
        And::right(minimal)
    apply(none)
    apply(Exists::intro, x)
    apply(And::intro)
    apply(And::intro)
    exact(And::left(hit))
    intro(same)
    apply(missing)
    rw(same.symm())
    exact(And::left(And::right(hit)))
    exact(And::right(hit))
}

proof fn minimalFromCount<A: Type>(R: fn(A, A) -> Prop, count: fn(Set<A>, Nat) -> Prop, n: Nat)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    requires one: forall |S: Set<A>| count(S, Nat::succ(0)) ->
        exists |d: A| S == singleton(d)
    requires pick: forall |m: Nat, S: Set<A>| count(S, Nat::succ(m)) ->
        exists |d: A| member(d, S)
    requires remove: forall |m: Nat, S: Set<A>, d: A|
        count(S, Nat::succ(m)) -> member(d, S) ->
            count(diff(S, singleton(d)), m)
    ensures forall |B: Set<A>| count(B, Nat::succ(n)) ->
        exists |u: A| member(u, B) && !(exists |x: A| member(x, B) && (R(x, u) && !(x == u)))
by {
    induction(n) {
        zero => {
            intro(B)
            intro(size)
            apply(Exists::elim, one(B, size))
            intro(d)
            intro(eq)
            rw(eq)
            apply(Exists::intro, d)
            apply(And::intro)
            exact(Eq::refl(d))
            intro(bad)
            apply(Exists::elim, bad)
            intro(x)
            intro(hit)
            exact(And::right(And::right(hit), And::left(hit)))
        },
        succ(k, ih) => {
            intro(B)
            intro(size)
            apply(Exists::elim, pick(Nat::succ(k), B, size))
            intro(b)
            intro(inside)
            smaller: count(diff(B, singleton(b)), Nat::succ(k)) :=
                remove(Nat::succ(k), B, b, size, inside)
            apply(Exists::elim, ih(diff(B, singleton(b)), smaller))
            intro(c)
            intro(minimal)
            split: R(b, c) || !R(b, c) := Classical::em
            apply(Or::elim, split)
            intro(link)
            apply(Exists::intro, b)
            exact(Lemma_6_2_1_1(A, R, B, b, c, order, inside, minimal, link))
            intro(missing)
            apply(Exists::intro, c)
            exact(Lemma_6_2_1_2(A, R, B, b, c, order, inside, minimal, missing))
        },
    }
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/finite.airr
airr query goal work/finite.airr:111:13 --json
```

The two lemmas use no axioms. The last proof uses excluded middle to decide `R(b, c)`. Its report lists `Classical.choice`, `Quot.sound` and `propext`.

## Inspect the smaller set

At line 111 the goal asks for a minimal element of B. The hypothesis `ih` begins with `forall |B: Set<A>|`, so we can apply it to **any** set of the smaller size. The fact `smaller` gives that size for `diff(B, singleton(b))`.

Try `ih(B, smaller)`. The evidence counts the set after removal, while B still contains b. Restore `ih(diff(B, singleton(b)), smaller)`. The universal quantifier over B is what makes this change of set possible.
