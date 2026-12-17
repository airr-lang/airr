# How do I give a function as a witness?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#witness) · Review [function graphs](11-functions.md) and [inverses](12-inverses.md). All checks run offline. For optional queries on proofs that use choice, use the [practice project settings](05-classical.md#inspect-a-classical-goal).

A ticket identifies a seat. A seat identifies a section. Can we give a single function that takes any ticket to its section? Later we will try a harder direction and pick a ticket for each section.

The examples follow sections 5.1, 5.3 and 5.4 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap5.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)).

## Construct the function

Read `exists |h: fn(A) -> C| ...` as “there is a function from A to C such that …”. The expected type tells AirR that the input x in `|x| g(f(x))` has type A. The closure captures f and g from this proof.

`work/strictClosure.airr`

```rust
proof fn make<A: Type, B: Type, C: Type>(f: fn(A) -> B, g: fn(B) -> C)
    ensures exists |h: fn(A) -> C| forall |a: A| h(a) == g(f(a))
by {
    apply(Exists::intro, |x| g(f(x)))
    intro(a)
    exact(Eq::refl(g(f(a))))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/strictClosure.airr
airr query goal work/strictClosure.airr:5:5 --json
```

After the witness step the goal is `forall |a: A| g(f(a)) == g(f(a))`. Introduce a and use reflexivity. Try replacing the closure with `|x| f(x)`. The result has type B. Restore the outer call to g to obtain C. This construction needs no axioms.

Theorem 5.1.5 asks for equality of graphs. Give the same witness, then follow the middle coordinate through the two graphs.

`work/composite.airr`

```rust
proof fn Theorem_5_1_5<A: Type, B: Type, C: Type>(f: fn(A) -> B, g: fn(B) -> C)
    ensures exists |h: fn(A) -> C| graph(h) == comp(graph(g), graph(f))
by {
    apply(Exists::intro, |x| g(f(x)))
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
airr check --offline --proof-axioms=lean-compatible --proof-report work/composite.airr
```

The report lists `Quot.sound` and `propext` through set extensionality. We still computed the witness directly.

## Recover a function from a graph

A relation F is the graph of some function exactly when every input has a unique output. The forward direction rewrites F to the given graph, including inside the uniqueness condition. For the reverse direction, `unique(a)` proves existence and uniqueness at input a.

* `Classical::choose(unique(a))` selects an output.
* `Classical::choose_spec(unique(a))` proves that this output belongs to the graph at a and that every other output equals it.

The helper changes the second coordinate of an edge using an equality. Keep both declarations together.

`work/recover.airr`

```rust
proof fn moveSecond<A: Type, B: Type>(F: Set<(A, B)>, a: A, b: B, c: B)
    requires same: b == c
    requires hit: member((a, b), F)
    ensures member((a, c), F)
by {
    rw(same.symm())
    exact(hit)
}

proof fn func_from_graph<A: Type, B: Type>(F: Set<(A, B)>)
    ensures (exists |f: fn(A) -> B| graph(f) == F) <->
        forall |a: A| exists |b: B| member((a, b), F) &&
            forall |c: B| member((a, c), F) -> c == b
by {
    apply(Iff::intro)
    intro(given)
    apply(Exists::elim, given)
    intro(f)
    intro(same)
    intro(a)
    apply(Exists::intro, f(a))
    rw(same.symm())
    apply(And::intro)
    exact(Eq::refl(f(a)))
    intro(c)
    intro(hit)
    exact(Eq::symm(hit))

    intro(unique)
    apply(Exists::intro, |a| Classical::choose(unique(a)))
    apply(Set::ext)
    intro(p)
    apply(Iff::intro)
    intro(edge)
    exact(moveSecond(A, B, F, p.0, Classical::choose(unique(p.0)), p.1,
        edge, And::left(Classical::choose_spec(unique(p.0)))))
    intro(pair)
    exact(Eq::symm(And::right(Classical::choose_spec(unique(p.0)), p.1, pair)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/recover.airr
```

In the last line, `And::right` extracts the uniqueness rule and applies it to the second coordinate and the edge. That gives the equality in the opposite direction. `Eq::symm` turns it around. The main proof uses `Classical.choice`, `Quot.sound` and `propext`.

## Choose a right inverse

Suppose every section has at least one ticket. Surjectivity supplies a proof of existence for each section. To choose a ticket for every section at once, use the same choice operation under a closure.

`work/select.airr`

```rust
proof fn select<A: Type, B: Type>(f: fn(A) -> B)
    requires onto: forall |b: B| exists |a: A| f(a) == b
    ensures exists |g: fn(B) -> A| forall |b: B| f(g(b)) == b
by {
    apply(Exists::intro, |y| Classical::choose(onto(y)))
    intro(b)
    exact(Classical::choose_spec(onto(b)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/select.airr
airr query goal work/select.airr:7:5 --json
```

The goal is `f(Classical::choose(onto(b))) == b`. The chosen ticket is a value. The specification proves the equality. Try replacing `choose_spec` by `choose` in the last line to see the type mismatch. The only axiom here is `Classical.choice`. The strict policy rejects this proof.

## Prove that the graph is exactly reversed

If f is also injective, every ticket for a given section must equal the chosen one. This completes Theorem 5.3.1.

`work/chooseInverse.airr`

```rust
proof fn Theorem_5_3_1<A: Type, B: Type>(f: fn(A) -> B)
    requires injective: forall |u: A, v: A| f(u) == f(v) -> u == v
    requires onto: forall |y: B| exists |x: A| f(x) == y
    ensures exists |g: fn(B) -> A| graph(g) == inv(graph(f))
by {
    apply(Exists::intro, |y| Classical::choose(onto(y)))
    apply(Set::ext)
    intro(p)
    apply(Iff::intro)
    intro(edge)
    rw(edge.symm())
    exact(Classical::choose_spec(onto(p.0)))
    intro(back)
    apply(injective, Classical::choose(onto(p.0)), p.1)
    exact(Eq::trans(Classical::choose_spec(onto(p.0)), Eq::symm(back)))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/chooseInverse.airr
airr query goal work/chooseInverse.airr:11:5 --json
```

At the query position the goal is `f(p.1) == p.0`. Use `edge` backwards to replace the ticket by the chosen ticket. In the converse direction, injectivity lets us compare outputs. Both outputs equal `p.0`. The report lists the same three axioms as the graph reconstruction.

## Close a set under two inputs

Theorem 5.4.9 extends [closure under one function](12-inverses.md#build-a-closure-by-intersection) to a binary operation. For example, start with a collection of lengths and allow addition of any two lengths in the collection. We seek the smallest set containing the starting lengths and closed under that operation.

`work/binaryClosure.airr`

```rust
proof fn Theorem_5_4_9<A: Type>(f: fn(A, A) -> A, B: Set<A>)
    ensures exists |C: Set<A>|
        (subset(B, C) && forall |x: A| member(x, C) ->
            forall |y: A| member(y, C) -> member(f(x, y), C)) &&
        forall |D: Set<A>|
            subset(B, D) && (forall |u: A| member(u, D) ->
                forall |v: A| member(v, D) -> member(f(u, v), D)) ->
            subset(C, D)
by {
    apply(Exists::intro, s_inter(closed_supersets(f, B)))
    apply(And::intro)
    apply(And::intro)
    intro(a)
    intro(start)
    intro(E)
    intro(valid)
    exact(And::left(valid, a, start))

    intro(x)
    intro(hx)
    intro(y)
    intro(hy)
    intro(F)
    intro(closed)
    exact(And::right(closed, x, hx(F, closed), y, hy(F, closed)))

    intro(D)
    intro(candidate)
    intro(z)
    intro(all)
    exact(all(D, candidate))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/binaryClosure.airr
airr query goal work/binaryClosure.airr:25:5 --json
```

At line 25 the goal is `member(f(x, y), F)`. The hypotheses `hx` and `hy` tell us that each input belongs to every candidate. Apply both to the same F and use its closure rule. No choice is needed.

Next, [prove a statement for every natural number](15-induction.md).
