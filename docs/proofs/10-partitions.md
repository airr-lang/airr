# Why do equivalence classes form a partition?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#relation) · Review [families of sets](04-sets.md) and [binary relations](08-relations.md). This proof runs offline. The optional query uses the [practice project settings](05-classical.md#inspect-a-classical-goal).

Think of students grouped by their birth month. Write `R(y, x)` when y and x were born in the same month. Each student belongs to a group. If two groups share a student they are the same group. Every group formed this way has a member, even if a particular month has no birthdays.

Theorem 4.5.4 in Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap4.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) asks for a proof with an arbitrary equivalence relation.

## Read the statement

| AirR | Meaning |
| --- | --- |
| `equiv_class(R, x)` | The set of y such that `R(y, x)` |
| `classes(R)` | The family of all sets of the form `equiv_class(R, x)` |
| `member(X, classes(R))` | There is a representative x whose class equals X |
| `member(a, s_union(classes(R)))` | Some class contains a |

The hypothesis gives reflexivity, symmetry and transitivity, in that order. The conclusion has three parts. The outer `&&` separates coverage from the other two. The inner `&&` separates disjointness from nonemptiness. The book defines an empty set by the absence of a witness, so the last part uses a double negation.

## Prove all three conditions

The helper `along` transports membership from Y to X given `X == Y`. Keep both declarations in one file.

`work/partition.airr`

```rust
proof fn along<A: Type>(X: Set<A>, Y: Set<A>, z: A)
    requires eq: X == Y
    requires h: member(z, Y)
    ensures member(z, X)
by {
    rw(eq)
    exact(h)
}

proof fn Theorem_4_5_4<A: Type>(R: fn(A, A) -> Prop)
    requires h: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A| R(x, y) -> R(y, x)) &&
         forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z))
    ensures (forall |a: A| member(a, s_union(classes(R)))) &&
        ((forall |X: Set<A>| member(X, classes(R)) ->
            forall |Y: Set<A>| member(Y, classes(R)) ->
                !(X == Y) -> !(exists |z: A| member(z, inter(X, Y)))) &&
         forall |Z: Set<A>| member(Z, classes(R)) -> !!(exists |w: A| member(w, Z)))
by {
    refl: forall |t: A| R(t, t) := And::left(h)
    sym: forall |u: A, v: A| R(u, v) -> R(v, u) :=
        And::left(And::right(h))
    trans: forall |x: A, y: A, z: A|
        R(x, y) -> R(y, z) -> R(x, z) := And::right(And::right(h))

    apply(And::intro)
    intro(a)
    apply(Exists::intro, equiv_class(R, a))
    apply(And::intro)
    apply(Exists::intro, a)
    exact(Eq::refl(equiv_class(R, a)))
    exact(refl(a))

    apply(And::intro)
    intro(X)
    intro(in_x)
    intro(Y)
    intro(in_y)
    intro(distinct)
    intro(overlap)
    apply(Exists::elim, in_x)
    intro(x)
    intro(hx)
    apply(Exists::elim, in_y)
    intro(y)
    intro(hy)
    apply(Exists::elim, overlap)
    intro(z)
    intro(shared)
    zx: R(z, x) := along(A, equiv_class(R, x), X, z, hx, And::left(shared))
    zy: R(z, y) := along(A, equiv_class(R, y), Y, z, hy, And::right(shared))
    xy: R(x, y) := trans(x, z, y, sym(z, x, zx), zy)
    apply(distinct)
    rw(hx.symm(), hy.symm())
    apply(Set::ext)
    intro(w)
    apply(Iff::intro)
    intro(wx)
    exact(trans(w, x, y, wx, xy))
    intro(wy)
    exact(trans(w, y, x, wy, sym(x, y, xy)))

    intro(Z)
    intro(in_z)
    intro(empty)
    apply(Exists::elim, in_z)
    intro(r)
    intro(hr)
    apply(empty)
    apply(Exists::intro, r)
    rw(hr.symm())
    exact(refl(r))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/partition.airr
```

Expect two reports. The helper uses no axioms. The main proof uses `Quot.sound` and `propext` through set extensionality.

## Follow the witnesses

**Coverage.** For a student a, choose a's class as the set and a as the representative. Reflexivity gives `R(a, a)`. Inspect the two obligations just before choosing the representative.

```sh
airr query goal work/partition.airr:31:5 --json
```

The first goal asks for a representative whose class is the chosen set. The second is `R(a, a)`.

**Disjointness.** If X and Y share a student z, open their representatives x and y. The two calls to `along` produce `R(z, x)` and `R(z, y)`. Symmetry gives `R(x, z)`. Transitivity gives `R(x, y)`. Now any w related to x is also related to y, and vice versa. Thus X and Y are equal, contradicting `distinct`.

Try replacing `sym(z, x, zx)` with `zx`. The step needs a link from x to z. Restore symmetry to get the required direction.

**Nonemptiness.** For a class Z, open its representative r. If Z were empty, r itself would contradict that premise. This proof introduces a double negation using a witness. It needs no classical rule to remove one.

Next, [read the graph of a function](11-functions.md).
