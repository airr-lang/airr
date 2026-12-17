# From a finite set to a minimal element

[Core setup](../README.md#setup) · [Glossary](../glossary.md#order) · Use the files from [orders](09-orders.md), [induction on a finite set](17-minimal-elements.md) and [counting](19-counting.md). The check runs offline. The optional query uses the [practice project settings](05-classical.md#inspect-a-classical-goal).

Example 6.2.1 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) starts with just a partial order. For **every** positive n and **every** set B of that size, find a minimal element. Exercise 6.2.3 strengthens the conclusion for a total order.

## Supply the counting predicate

A positive natural number must be a successor. In the zero branch the premise would say that one is at most zero. In the successor branch, pass `numElts` itself as the predicate in `minimalFromCount`.

The application asks for the three counting rules in order. Use the forward direction of the singleton equivalence, then the positive-size theorem, then the removal theorem. This proves the result for every B at once. None of the three rules is a premise of the finished theorem.

## Turn a minimal element into a least one

In a total order, every element is comparable with the minimal one. Theorem 4.4.6 part 3 already proved that this makes it a least element. Use that result on the witness returned by Example 6.2.1.

Save these two declarations as the last part of the proof file.

`work/finish.part`

```rust
proof fn Example_6_2_1<A: Type>(R: fn(A, A) -> Prop)
    requires order: (forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)
    ensures forall |n: Nat| Nat::succ(0) <= n -> forall |B: Set<A>| numElts(B, n) ->
        exists |u: A| member(u, B) && !(exists |x: A| member(x, B) && (R(x, u) && !(x == u)))
by {
    intro(n)
    cases(n) {
        zero => {
            intro(pos)
            apply(False::elim)
            exact(Nat::not_succ_le_zero(0, pos))
        },
        succ(k) => {
            intro(pos)
            apply(minimalFromCount, A, R, numElts, k, order)
            intro(S)
            intro(size)
            exact(Iff::mp(one_elt_iff_singleton(A, S), size))
            intro(m)
            intro(T)
            intro(total)
            exact(nonempty_of_pos_numElts(A, T, Nat::succ(m), total, Nat::zero_lt_succ(m)))
            intro(p)
            intro(U)
            intro(d)
            intro(more)
            intro(inside)
            exact(remove_one_numElts(A, U, p, d, more, inside))
        },
    }
}

proof fn Exercise_6_2_3<A: Type>(R: fn(A, A) -> Prop)
    requires total: ((forall |x: A| R(x, x)) &&
        ((forall |x: A, y: A, z: A|
            R(x, y) -> R(y, z) -> R(x, z)) &&
         forall |x: A, y: A|
            R(x, y) -> R(y, x) -> x == y)) &&
        forall |x: A, y: A| R(x, y) || R(y, x)
    ensures forall |n: Nat| Nat::succ(0) <= n -> forall |B: Set<A>| numElts(B, n) ->
        exists |b: A| member(b, B) && forall |x: A| member(x, B) -> R(b, x)
by {
    intro(n)
    intro(pos)
    intro(B)
    intro(size)
    apply(Exists::elim, Example_6_2_1(A, R, And::left(total), n, pos, B, size))
    intro(b)
    intro(minimal)
    apply(Exists::intro, b)
    exact(Theorem_4_4_6_3(A, R, B, b, total, minimal))
}
```

## Run the combined file

Keep a final newline in each file. Run the commands from the directory containing `work`.

```sh
cat work/finite.airr work/total.airr work/counting.airr work/finish.part > work/finiteOrders.airr
airr check --offline --proof-axioms=lean-compatible --proof-report work/finiteOrders.airr
airr query goal work/finiteOrders.airr:365:13 --json
```

On the first `intro(S)` after `apply(minimalFromCount, ...)`, the first goal asks for the singleton rule. Try `Iff::mpr` in place of `Iff::mp`. That direction expects a singleton and proves its size. Restore `Iff::mp` to use the size you have.

The last two reports list `Classical.choice`, `Quot.sound` and `propext`. The earlier proofs in the combined file keep their own reports.

Next, [extend the order at a single point](21-order-extension.md).
