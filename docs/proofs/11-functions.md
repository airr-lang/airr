# How do functions compose?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#bijection) · Review [ordered pairs](08-relations.md). All checks run offline. Install query to inspect the goals.

Suppose f maps each ticket to a seat and g maps each seat to a section. Two tickets can reach the same section by way of different seats. What would let us work backwards and show that the tickets are the same?

Sections 5.1 and 5.2 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap5.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) study functions through their graphs and through what they do to inputs.

## Read the graph

For `f: fn(A) -> B`, the graph has type `Set<(A, B)>`. A pair belongs to it exactly when the second coordinate is the output for the first.

`work/graph.airr`

```rust
proof fn graph_def<A: Type, B: Type>(f: fn(A) -> B, a: A, b: B)
    ensures member((a, b), graph(f)) <-> f(a) == b
by {
    apply(Iff::intro)
    intro(pair)
    exact(pair)
    intro(value)
    exact(value)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/graph.airr
```

Both directions use the same evidence. The checker reduces membership in the graph to an equality.

Each input has exactly one output. Supply f(a) as the witness. If c is another output, the edge gives `f(a) == c`. Reverse it to match the uniqueness goal.

`work/graphUnique.airr`

```rust
proof fn graphUnique<A: Type, B: Type>(f: fn(A) -> B)
    ensures forall |a: A| exists |b: B| member((a, b), graph(f)) &&
        forall |c: B| member((a, c), graph(f)) -> c == b
by {
    intro(a)
    apply(Exists::intro, f(a))
    apply(And::intro)
    exact(Eq::refl(f(a)))
    intro(c)
    intro(edge)
    exact(Eq::symm(edge))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/graphUnique.airr
```

## Turn pointwise agreement into equality

In Theorem 5.1.4 we know how to prove an equality for *each* input. To prove equality of the functions, apply function extensionality, then introduce one arbitrary input.

`work/pointwise.airr`

```rust
proof fn Theorem_5_1_4<A: Type, B: Type>(f: fn(A) -> B, g: fn(A) -> B)
    ensures (forall |a: A| f(a) == g(a)) -> f == g
by {
    intro(agree)
    apply(funext)
    intro(x)
    exact(agree(x))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/pointwise.airr
```

Try replacing the last three steps with `exact(agree)`. The checker expects `f == g`, while `agree` still takes an argument. Restore `apply(funext)` and the two steps that prove its premise. The report lists `Quot.sound` through `funext`.

## Compose functions and graphs

For Theorem 5.1.5 the book asks for some function with the composite graph. Here we verify the particular choice `comp(g, f)` directly. The same spelling `comp` works for functions and for sets of pairs. In either case f comes first in the calculation.

`work/graphComp.airr`

```rust
proof fn graphComp<A: Type, B: Type, C: Type>(f: fn(A) -> B, g: fn(B) -> C)
    ensures graph(comp(g, f)) == comp(graph(g), graph(f))
by {
    apply(Set::ext)
    intro(p)
    apply(Iff::intro)
    intro(result)
    apply(Exists::intro, f(p.0))
    exact(And::intro(Eq::refl(f(p.0)), result))
    intro(path)
    apply(Exists::elim, path)
    intro(b)
    intro(edges)
    rw(And::left(edges))
    exact(And::right(edges))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/graphComp.airr
```

On the way out, choose f(p.0) as the middle coordinate. On the way back, `edges` gives `f(p.0) == b` and `g(b) == p.1`. Rewriting by the first equality makes the second one fit. The report lists `Quot.sound` and `propext` through set extensionality.

Recall [associativity for relations](08-relations.md). Both ways to compose three functions compute the very same expression `h(g(f(x)))`. Use reflexivity.

`work/fnAssoc.airr`

```rust
proof fn fnAssoc<A: Type, B: Type, C: Type, D: Type>(
    f: fn(A) -> B, g: fn(B) -> C, h: fn(C) -> D)
    ensures comp(h, comp(g, f)) == comp(comp(h, g), f)
by {
    exact(Eq::refl(comp(h, comp(g, f))))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/fnAssoc.airr
```

## Cancel two injective functions

A function is injective if equal outputs force equal inputs. In Theorem 5.2.5(1), work from the outer function g back to the inner function f.

`work/injective.airr`

```rust
proof fn Theorem_5_2_5_1<A: Type, B: Type, C: Type>(f: fn(A) -> B, g: fn(B) -> C)
    ensures (forall |a: A, b: A| f(a) == f(b) -> a == b) ->
        (forall |u: B, v: B| g(u) == g(v) -> u == v) ->
            forall |x: A, y: A| g(f(x)) == g(f(y)) -> x == y
by {
    intro(first)
    intro(second)
    intro(x)
    intro(y)
    intro(same)
    mid: f(x) == f(y) := second(f(x), f(y), same)
    exact(first(x, y, mid))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/injective.airr
airr query goal work/injective.airr:11:5 --json
```

At the query position the goal is `x == y`. We have `same: g(f(x)) == g(f(y))`. The inputs to g are seats, so pass `f(x)` and `f(y)` to `second`. The result `mid` is exactly the equality `first` needs.

## Find a preimage twice

A function is surjective if each output has at least one input. For Theorem 5.2.5(2), pick a section z. Use surjectivity of g to get a seat y in that section. Then use surjectivity of f to find a ticket x for that seat.

`work/surjective.airr`

```rust
proof fn Theorem_5_2_5_2<A: Type, B: Type, C: Type>(f: fn(A) -> B, g: fn(B) -> C)
    ensures (forall |b: B| exists |a: A| f(a) == b) ->
        (forall |c: C| exists |b: B| g(b) == c) ->
            forall |z: C| exists |x: A| g(f(x)) == z
by {
    intro(first)
    intro(second)
    intro(z)
    apply(Exists::elim, second(z))
    intro(y)
    intro(hy)
    apply(Exists::elim, first(y))
    intro(x)
    intro(hx)
    apply(Exists::intro, x)
    rw(hx)
    exact(hy)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/surjective.airr
airr query goal work/surjective.airr:15:5 --json
```

At line 15 the goal is `exists |x: A| g(f(x)) == z`. The local x has type A. Try using y instead. It has type B, so it cannot serve as this witness. With x back in place, rewriting by `hx` leaves `g(y) == z`.

Next, [use an inverse to recover an input](12-inverses.md).
