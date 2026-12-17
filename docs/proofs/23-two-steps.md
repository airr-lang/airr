# Reach every member in two steps

[Core setup](../README.md#setup) · [Glossary](../glossary.md#induction) · Keep `work/counting.airr` from [counting](19-counting.md). Review [predicate witnesses](22-relation-witnesses.md). The check runs offline. For the query use the [practice project settings](05-classical.md#inspect-a-classical-goal).

Exercise 6.2.4a of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) starts with a relation R. For each pair x and y, at least one of `R(x, y)` and `R(y, x)` holds. We can have both. We have no transitivity assumption.

Given a finite nonempty set B, find a member x from which every member y can be reached in two steps. The intermediate point z must satisfy `R(x, z)` and `R(z, y)`. A direct edge suffices too, since comparing x with itself gives `R(x, x)`.

## Strengthen the induction hypothesis

Choose a member b. If `R(b, y)`, any x with `R(x, b)` reaches y through b. For the remaining targets y, we know `R(y, b)`. We would like to apply induction to just those members that point to b. Removing b gives us a count for the smaller set. We have no count for this more selective group.

Let the induction hypothesis accept **any predicate P** on the counted set. It finds a starting point among members satisfying P and reaches every other member satisfying P. We must also supply a witness that at least one member qualifies.

1. Pick a qualifying b.
2. If another qualifying member points to b, remove b and pass `|t| P(t) && R(t, b)` to the induction hypothesis. Its answer x points to b. Use b as the intermediate point for targets that b reaches directly. Use the smaller proof for the other targets.
3. Otherwise choose b itself. A qualifying target that b could not reach directly would contradict the absence of another qualifying member pointing to b.

Finally, `|a| a == a` selects every member, giving the original result.

## Check the proof

Save the declarations below. Combine them with the counting proofs, keeping a final newline in each file.

`work/king.part`

```rust
proof fn selfEdge<A: Type>(R: fn(A, A) -> Prop, a: A)
    requires compare: forall |x: A, y: A| R(x, y) || R(y, x)
    ensures R(a, a)
by {
    apply(Or::elim, compare(a, a))
    intro(left)
    exact(left)
    intro(right)
    exact(right)
}

proof fn twoStepsWhere<A: Type>(R: fn(A, A) -> Prop)
    requires compare: forall |x: A, y: A| R(x, y) || R(y, x)
    ensures forall |n: Nat, B: Set<A>|
        numElts(B, n) ->
        forall |P: fn(A) -> Prop|
            (exists |a: A| member(a, B) && P(a)) ->
            exists |x: A|
                (member(x, B) && P(x)) &&
                forall |y: A|
                    member(y, B) -> P(y) ->
                    exists |z: A| R(x, z) && R(z, y)
by {
    intro(n)
    induction(n) {
        zero => {
            intro(B)
            intro(size)
            intro(P)
            intro(some)
            empty: !(exists |x: A| member(x, B)) := Iff::mp(zero_elts_iff_empty(A, B), size)
            apply(Exists::elim, some)
            intro(a)
            intro(found)
            apply(False::elim)
            exact(empty(Exists::intro(a, And::left(found))))
        },
        succ(k, ih) => {
            intro(B)
            intro(size)
            intro(P)
            intro(some)
            apply(Exists::elim, some)
            intro(b)
            intro(first)
            hb: member(b, B) := And::left(first)
            split: (exists |c: A| member(c, diff(B, singleton(b))) && (P(c) && R(c, b))) ||
                !(exists |c: A| member(c, diff(B, singleton(b))) && (P(c) && R(c, b))) := Classical::em
            apply(Or::elim, split)
            intro(others)
            smaller: numElts(diff(B, singleton(b)), k) := remove_one_numElts(A, B, k, b, size, hb)
            apply(Exists::elim, ih(diff(B, singleton(b)), smaller, |t| P(t) && R(t, b), others))
            intro(x)
            intro(best)
            apply(Exists::intro, x)
            apply(And::intro)
            exact(And::intro(And::left(And::left(And::left(best))),
                And::left(And::right(And::left(best)))))
            intro(y)
            intro(hy)
            intro(py)
            xb: R(x, b) := And::right(And::right(And::left(best)))
            apply(Or::elim, compare(b, y))
            intro(byEdge)
            exact(Exists::intro(b, And::intro(xb, byEdge)))
            intro(yb)
            equal: y == b || !(y == b) := Classical::em
            apply(Or::elim, equal)
            intro(same)
            rw(same)
            exact(Exists::intro(b, And::intro(xb, selfEdge(A, R, b, compare))))
            intro(ne)
            exact(And::right(best, y, And::intro(hy, ne), And::intro(py, yb)))

            intro(none)
            apply(Exists::intro, b)
            apply(And::intro)
            exact(first)
            intro(v)
            intro(hv)
            intro(pv)
            apply(Exists::intro, b)
            apply(And::intro)
            exact(selfEdge(A, R, b, compare))
            apply(Or::elim, compare(b, v))
            intro(forward)
            exact(forward)
            intro(back)
            apply(Classical::byContradiction)
            intro(no)
            apply(none)
            apply(Exists::intro, v)
            apply(And::intro)
            apply(And::intro)
            exact(hv)
            intro(eq)
            apply(no)
            rw(eq)
            exact(selfEdge(A, R, b, compare))
            exact(And::intro(pv, back))
        },
    }
}

proof fn Exercise_6_2_4a<A: Type>(R: fn(A, A) -> Prop)
    requires compare: forall |x: A, y: A| R(x, y) || R(y, x)
    ensures forall |n: Nat| Nat::succ(0) <= n ->
        forall |B: Set<A>| numElts(B, n) ->
            exists |x: A| member(x, B) &&
                forall |y: A| member(y, B) ->
                    exists |z: A| R(x, z) && R(z, y)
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
            intro(B)
            intro(size)
            apply(Exists::elim, nonempty_of_pos_numElts(A, B, Nat::succ(k), size, Nat::zero_lt_succ(k)))
            intro(b)
            intro(hb)
            apply(Exists::elim, twoStepsWhere(A, R, compare, Nat::succ(k), B, size, |a| a == a,
                Exists::intro(b, And::intro(hb, Eq::refl(b)))))
            intro(x)
            intro(best)
            apply(Exists::intro, x)
            apply(And::intro)
            exact(And::left(And::left(best)))
            intro(y)
            intro(hy)
            exact(And::right(best, y, hy, Eq::refl(y)))
        },
    }
}
```

```sh
cat work/counting.airr work/king.part > work/king.airr
airr check --offline --proof-axioms=lean-compatible --proof-report work/king.airr
airr query goal work/king.airr:210:5 --json
airr query goal work/king.airr:240:13 --json
```

Before `intro(n)`, read the last three quantifiers in order. Choose a single `x` before considering any target `y`. The intermediate point `z` can depend on `y`. The query expands `numElts(B, n)` into its definition using a bijection.

Before `intro(best)` the goal shows the promise returned by induction. Look for `P(x) && R(x, b)`. Try replacing `R(t, b)` with `R(b, t)` in the closure. The witness `others` points the wrong way for that predicate. Restore the direction towards b.

The helper `selfEdge` uses no axioms. The two other new proofs use `Classical.choice`, `Quot.sound` and `propext`.

Next, [find a preimage on a finite set](24-finite-functions.md).
