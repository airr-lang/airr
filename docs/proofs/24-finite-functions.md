# Why must an injection hit every member of a finite closed set?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#bijection) · Keep `work/counting.airr` from [counting](19-counting.md). Review [injections](11-functions.md) and [closure under a function](12-inverses.md). The check runs offline. For the query use the [practice project settings](05-classical.md#inspect-a-classical-goal).

The last function exercise in section 6.2 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)), `Like_Exercise_6_2_16`, gives an injective function f from A to A. Suppose B is finite and closed under f. Every input in B gives an output in B. Prove that for every y in B there is an x in B with `f(x) == y`.

## Remove the output that seems to be missing

Suppose no input in B maps to y. Remove y from B. Every remaining input still maps into B, and none can map to y. The smaller set is therefore closed too.

Now look at **f(y)**. Closure puts it in B, and our assumption rules out `f(y) == y`. So f(y) belongs to the smaller set. By induction it has a preimage x in that smaller set. Injectivity turns `f(x) == f(y)` into `x == y`. But y was removed.

The helpers `avoidMissing` and `restrictClosed` make the two uses of the missing-output assumption explicit. The induction starts at size zero, where there is no y to consider.

## Check the proof

Save these declarations and combine them with the counting proofs. End each file with a newline.

`work/surj.part`

```rust
proof fn avoidMissing<A: Type>(f: fn(A) -> A, B: Set<A>, y: A)
    requires missing: !(exists |x: A| member(x, B) && f(x) == y)
    ensures forall |x: A| member(x, B) -> !(f(x) == y)
by {
    intro(x)
    intro(hx)
    intro(hit)
    exact(missing(Exists::intro(x, And::intro(hx, hit))))
}

proof fn restrictClosed<A: Type>(f: fn(A) -> A, B: Set<A>, y: A)
    requires closed: forall |x: A| member(x, B) -> member(f(x), B)
    requires avoids: forall |x: A| member(x, B) -> !(f(x) == y)
    ensures forall |x: A| member(x, diff(B, singleton(y))) ->
        member(f(x), diff(B, singleton(y)))
by {
    intro(x)
    intro(hx)
    inside: member(x, B) := And::left(hx)
    exact(And::intro(closed(x, inside), avoids(x, inside)))
}

proof fn Like_Exercise_6_2_16<A: Type>(f: fn(A) -> A)
    requires inj: forall |x: A, y: A| f(x) == f(y) -> x == y
    ensures forall |n: Nat, B: Set<A>| numElts(B, n) ->
        (forall |x: A| member(x, B) -> member(f(x), B)) ->
        forall |y: A| member(y, B) -> exists |x: A| member(x, B) && f(x) == y
by {
    intro(n)
    induction(n) {
        zero => {
            intro(B)
            intro(size)
            intro(closed)
            intro(y)
            intro(hy)
            empty: !(exists |x: A| member(x, B)) := Iff::mp(zero_elts_iff_empty(A, B), size)
            apply(False::elim)
            exact(empty(Exists::intro(y, hy)))
        },
        succ(k, ih) => {
            intro(B)
            intro(size)
            intro(closed)
            intro(y)
            intro(hy)
            apply(Classical::byContradiction)
            intro(missing)
            smaller: numElts(diff(B, singleton(y)), k) := remove_one_numElts(A, B, k, y, size, hy)
            avoids: forall |x: A| member(x, B) -> !(f(x) == y) :=
                avoidMissing(A, f, B, y, missing)
            kept: member(f(y), diff(B, singleton(y))) :=
                And::intro(closed(y, hy), avoids(y, hy))
            apply(Exists::elim, ih(diff(B, singleton(y)), smaller,
                restrictClosed(A, f, B, y, closed, avoids), f(y), kept))
            intro(x)
            intro(pair)
            exact(And::right(And::left(pair), inj(x, y, And::right(pair))))
        },
    }
}
```

```sh
cat work/counting.airr work/surj.part > work/surj.airr
airr check --offline --proof-axioms=lean-compatible --proof-report work/surj.airr
airr query goal work/surj.airr:244:13 --json
```

At the last line of the successor branch the goal is `False`. The left part of `pair` includes `!(x == y)`, while its right part gives `f(x) == f(y)`. Try `inj(y, x, And::right(pair))`. That call needs the equality in the other direction. Restore `inj(x, y, And::right(pair))`.

The two helpers use no axioms. The final proof uses classical contradiction and reports `Classical.choice`, `Quot.sound` and `propext`.

Next, [prove a lower bound for factorials](25-factorial.md).
