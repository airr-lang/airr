# Give a relation as a witness

[Core setup](../README.md#setup) · [Glossary](../glossary.md#predicate) · Keep the files from [counting](19-counting.md) and [extending a partial order](21-order-extension.md). The checks run offline. Use the [practice project settings](05-classical.md#inspect-a-classical-goal) for queries in compatible mode.

Section 6.2 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) asks us to construct a new order. A binary relation on A is a function that takes two elements of A and returns a proposition. Use `exists |T: fn(A, A) -> Prop| ...` to ask for such a function.

## Start with one comparison

The first proof only asks that T preserve the comparisons in R. Use the construction from the previous page. The two nested closures bind the inputs of T. The chosen point b and the original relation R come from the surrounding proof.

`work/expand.airr`

```rust
proof fn expand<A: Type>(R: fn(A, A) -> Prop, b: A)
    ensures exists |T: fn(A, A) -> Prop|
        forall |x: A, y: A| R(x, y) -> T(x, y)
by {
    apply(Exists::intro, |x| |y| R(x, y) || (R(x, b) && !R(y, b)))
    intro(u)
    intro(v)
    intro(old)
    exact(Or::inl(old))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/expand.airr
airr query goal work/expand.airr:6:5 --json
```

At line 6, T has disappeared. Its definition replaces `T(x, y)` in the goal. The old comparison is exactly the left branch of the disjunction, so `Or::inl` suffices. This proof uses no axioms.

Try reversing x and y in the **first** call to R inside the closure. A proof of `R(u, v)` cannot establish `R(v, u)`. Restore the original order of the inputs.

## Make every element of B comparable with everything

Exercise 6.2.2 asks for more. Starting with a partial order R and a finite subset B, find a partial order T with two properties.

* Every comparison in R remains true in T.
* Each element of B is comparable in T with every element of A, including those outside B.

If B is empty, choose R. Otherwise remove one element b and use the induction hypothesis to obtain an order U for the smaller set. Extend **U** at b. Starting over from R here would lose the comparisons we gained by induction.

For a member a of B, split on `a == b`. The chosen point is comparable with everything by `extendPO_all_comp`. Every other member was already comparable with everything in U. Both possible directions survive the extension.

## Get a total order

Example 6.2.2 assumes that the whole type is finite. Use `Set::univ(A)` for the set of all elements of A. Membership reduces to `x == x`, so `Eq::refl(x)` lets us compare x with any y. The resulting order is total.

Save both proofs below, then combine the files from the directory containing `work`. End each file with a newline.

`work/complete.part`

```rust
proof fn Exercise_6_2_2<A: Type>(R: fn(A, A) -> Prop)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    ensures forall |n: Nat, B: Set<A>| numElts(B, n) ->
        exists |T: fn(A, A) -> Prop|
            ((forall |x: A| T(x, x)) &&
                ((forall |x: A, y: A, z: A|
                    T(x, y) -> T(y, z) -> T(x, z)) &&
                 forall |x: A, y: A|
                    T(x, y) -> T(y, x) -> x == y)) &&
            ((forall |x: A, y: A| R(x, y) -> T(x, y)) &&
             forall |x: A| member(x, B) -> forall |y: A| T(x, y) || T(y, x))
by {
    intro(n)
    induction(n) {
        zero => {
            intro(B)
            intro(size)
            empty: !(exists |x: A| member(x, B)) := Iff::mp(zero_elts_iff_empty(A, B), size)
            apply(Exists::intro, R)
            apply(And::intro)
            exact(order)
            apply(And::intro)
            intro(x)
            intro(y)
            intro(edge)
            exact(edge)
            intro(z)
            intro(hz)
            apply(False::elim)
            exact(empty(Exists::intro(z, hz)))
        },
        succ(k, ih) => {
            intro(B)
            intro(size)
            apply(Exists::elim, nonempty_of_pos_numElts(A, B, Nat::succ(k),
                size, Nat::zero_lt_succ(k)))
            intro(b)
            intro(hb)
            smaller: numElts(diff(B, singleton(b)), k) := remove_one_numElts(A, B, k, b, size, hb)
            apply(Exists::elim, ih(diff(B, singleton(b)), smaller))
            intro(U)
            intro(facts)
            apply(Exists::intro, |x| |y| U(x, y) || (U(x, b) && !U(y, b)))
            apply(And::intro)
            exact(extendPO_is_po(A, U, b, And::left(facts)))
            apply(And::intro)
            intro(u)
            intro(v)
            intro(old)
            exact(extendPO_extends(A, U, b, u, v, And::left(And::right(facts), u, v, old)))
            intro(a)
            intro(ha)
            split: a == b || !(a == b) := Classical::em
            apply(Or::elim, split)
            intro(same)
            rw(same)
            exact(extendPO_all_comp(A, U, b, And::left(facts)))
            intro(other)
            intro(c)
            kept: member(a, diff(B, singleton(b))) := And::intro(ha, other)
            apply(Or::elim, And::right(And::right(facts), a, kept, c))
            intro(forward)
            exact(Or::inl(extendPO_extends(A, U, b, a, c, forward)))
            intro(back)
            exact(Or::inr(extendPO_extends(A, U, b, c, a, back)))
        },
    }
}

proof fn Example_6_2_2<A: Type>(R: fn(A, A) -> Prop)
    requires finite: exists |n: Nat| numElts(Set::univ(A), n)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    ensures exists |T: fn(A, A) -> Prop|
        (((forall |x: A| T(x, x)) &&
            ((forall |x: A, y: A, z: A|
                T(x, y) -> T(y, z) -> T(x, z)) &&
             forall |x: A, y: A|
                T(x, y) -> T(y, x) -> x == y)) &&
         forall |x: A, y: A| T(x, y) || T(y, x)) &&
        forall |x: A, y: A| R(x, y) -> T(x, y)
by {
    apply(Exists::elim, finite)
    intro(n)
    intro(size)
    apply(Exists::elim, Exercise_6_2_2(A, R, order, n, Set::univ(A), size))
    intro(T)
    intro(facts)
    apply(Exists::intro, T)
    apply(And::intro)
    apply(And::intro)
    exact(And::left(facts))
    intro(x)
    intro(y)
    exact(And::right(And::right(facts), x, Eq::refl(x), y))
    exact(And::left(And::right(facts)))
}
```

```sh
cat work/counting.airr work/extend.airr work/complete.part > work/complete.airr
airr check --offline --proof-axioms=lean-compatible --proof-report work/complete.airr
airr query goal work/complete.airr:362:13 --json
```

The query stops before the successor branch supplies its witness. The goal asks for a binary predicate `T` on A, and `facts` records what U achieved for the smaller set. The last two reports list `Classical.choice`, `Quot.sound` and `propext`.

Next, [find a starting point for two-step paths](23-two-steps.md).
