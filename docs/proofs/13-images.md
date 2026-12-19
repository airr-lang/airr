# When do images preserve set operations?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#image-and-preimage) · Review [injectivity](11-functions.md) and [set equality](06-set-equality.md). All checks run offline. The optional query shows two existential goals inside a conjunction.

Section 5.5 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap5.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) asks how a function moves sets between its domain and codomain.

## Image and inverse image

To put b in the image of X, supply an input from X and show that its value is b. To put a in the inverse image of Y, just check its value. An inverse image makes sense even when the function has no inverse.

`work/image.airr`

```rust
proof fn image_def<A: Type, B: Type>(f: fn(A) -> B, X: Set<A>, b: B)
    ensures member(b, image(f, X)) <-> exists |x: A| member(x, X) && f(x) == b
by {
    apply(Iff::intro)
    intro(h)
    exact(h)
    intro(pair)
    exact(pair)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/image.airr
```

`work/preimage.airr`

```rust
proof fn inverse_image_def<A: Type, B: Type>(f: fn(A) -> B, Y: Set<B>, a: A)
    ensures member(a, inverse_image(f, Y)) <-> member(f(a), Y)
by {
    apply(Iff::intro)
    intro(h)
    exact(h)
    intro(hit)
    exact(hit)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/preimage.airr
```

## Share one witness

In Theorem 5.5.2(1), an input a in both W and X can serve as the witness for each image.

`work/imageInter.airr`

```rust
proof fn Theorem_5_5_2_1<A: Type, B: Type>(f: fn(A) -> B, W: Set<A>, X: Set<A>)
    ensures subset(image(f, inter(W, X)), inter(image(f, W), image(f, X)))
by {
    intro(y)
    intro(both)
    apply(Exists::elim, both)
    intro(a)
    intro(hit)
    apply(And::intro)
    apply(Exists::intro, a)
    exact(And::intro(And::left(And::left(hit)), And::right(hit)))
    apply(Exists::intro, a)
    exact(And::intro(And::right(And::left(hit)), And::right(hit)))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/imageInter.airr
airr query goal work/imageInter.airr:6:5 --json
```

At line 6 you need a witness in W and a witness in X, both mapping to y. Eliminate `both` once. The left half of `hit` proves the two memberships. Its right half proves the same output equation for both witnesses.

## Combine two witnesses

The reverse direction gives you two possibly different inputs b and c. Theorem 5.5.2(2) assumes injectivity, so once you know `f(b) == f(c)` you can move membership in X from c to b.

`work/imageEq.airr`

```rust
proof fn Theorem_5_5_2_2<A: Type, B: Type>(f: fn(A) -> B, W: Set<A>, X: Set<A>)
    requires injective: forall |u: A, v: A| f(u) == f(v) -> u == v
    ensures image(f, inter(W, X)) == inter(image(f, W), image(f, X))
by {
    apply(Set::ext)
    intro(y)
    apply(Iff::intro)
    intro(both)
    apply(Exists::elim, both)
    intro(a)
    intro(hit)
    apply(And::intro)
    apply(Exists::intro, a)
    exact(And::intro(And::left(And::left(hit)), And::right(hit)))
    apply(Exists::intro, a)
    exact(And::intro(And::right(And::left(hit)), And::right(hit)))

    intro(two)
    apply(Exists::elim, And::left(two))
    intro(b)
    intro(left)
    apply(Exists::elim, And::right(two))
    intro(c)
    intro(right)
    fb: f(b) == y := And::right(left)
    fc: f(c) == y := And::right(right)
    apply(Exists::intro, b)
    apply(And::intro)
    apply(And::intro)
    exact(And::left(left))
    bc: b == c := injective(b, c, Eq::trans(fb, Eq::symm(fc)))
    rw(bc)
    exact(And::left(right))
    exact(fb)
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/imageEq.airr
```

Try `Eq::trans(fb, fc)`. Both equations end at y. Reverse the second one with `Eq::symm(fc)` so the chain goes from f(b) to y to f(c).

You can name the middle term with `Eq::trans(fb, b = y, Eq::symm(fc))`. For a goal of `f(b) == f(c)`, `apply(Eq::trans(b = y))` leaves two goals, `f(b) == y` and `y == f(c)`. If you already have `fb`, use `apply(Eq::trans, fb)` to leave only the second goal.

## Test the difference law

Take W = {0}, X = {1} and a constant function with value 7. The image of W minus X contains 7. Taking the two images first and subtracting gives the empty set. This counterexample rules out the unrestricted image equality in the section's project.

With injectivity, any input b in X mapping to the same output as a must equal a. That contradicts `outside`. In the reverse direction, membership of c in X would put the output in the image of X, contradicting `missing` directly.

`work/imageDiff.airr`

```rust
proof fn imageDiff<A: Type, B: Type>(f: fn(A) -> B, W: Set<A>, X: Set<A>)
    requires injective: forall |u: A, v: A| f(u) == f(v) -> u == v
    ensures image(f, diff(W, X)) == diff(image(f, W), image(f, X))
by {
    apply(Set::ext)
    intro(y)
    apply(Iff::intro)
    intro(left)
    apply(Exists::elim, left)
    intro(a)
    intro(hit)
    fa: f(a) == y := And::right(hit)
    outside: !member(a, X) := And::right(And::left(hit))
    apply(And::intro)
    apply(Exists::intro, a)
    exact(And::intro(And::left(And::left(hit)), fa))
    intro(inside)
    apply(Exists::elim, inside)
    intro(b)
    intro(other)
    fb: f(b) == y := And::right(other)
    same: a == b := injective(a, b, Eq::trans(fa, Eq::symm(fb)))
    apply(outside)
    rw(same)
    exact(And::left(other))

    intro(right)
    apply(Exists::elim, And::left(right))
    intro(c)
    intro(w)
    fc: f(c) == y := And::right(w)
    missing: !member(y, image(f, X)) := And::right(right)
    apply(Exists::intro, c)
    apply(And::intro)
    apply(And::intro)
    exact(And::left(w))
    intro(in_x)
    exact(missing(Exists::intro(c, And::intro(in_x, fc))))
    exact(fc)
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/imageDiff.airr
```

Both image equalities use set extensionality, which accounts for `Quot.sound` and `propext`.

For inverse images, both sides reduce to the same condition on a, namely `member(f(a), Y) && !member(f(a), Z)`. Reflexivity suffices. Try removing the injectivity premise from the previous file and find the step that has no counterpart here.

`work/preDiff.airr`

```rust
proof fn preimageDiff<A: Type, B: Type>(f: fn(A) -> B, Y: Set<B>, Z: Set<B>)
    ensures inverse_image(f, diff(Y, Z)) == diff(inverse_image(f, Y), inverse_image(f, Z))
by {
    exact(Eq::refl(inverse_image(f, diff(Y, Z))))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/preDiff.airr
```

Next, [give a function as a witness](14-function-witnesses.md).
