# How many elements does a set have?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#bijection) · Start with [subtypes](18-subtypes.md). The check runs offline. For the query use the [practice project settings](05-classical.md#inspect-a-classical-goal).

Section 8.1½ of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap8.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) supplies the counting rules needed in [section 6.2](17-minimal-elements.md). We will prove all four.

| AirR expression | Meaning |
| --- | --- |
| `initial(n)` | The set of natural numbers i with i < n |
| `equinum(I, S)` | Some function from members of I to members of S is both injective and onto |
| `numElts(S, n)` | `equinum(initial(n), S)` |

For named sets I and S, opening the existential in `equinum(I, S)` gives a function `f: fn(Subtype<I>) -> Subtype<S>`. Its two guarantees are easy to tell apart. `And::left(bij)` recovers equality of inputs from equality of outputs. `And::right(bij, y)` finds an input that maps to y.

## Read the proof in four steps

1. **Positive size.** Zero is an allowed index. Apply f to it and read the membership proof of the result.
2. **Size zero.** A member would have a preimage below zero. Conversely, when S is empty, both the domain and codomain are empty. `False::elim` defines the function on the impossible input.
3. **Remove one member.** Find the index k of the member being removed. Send each new index i to its old position with `Nat::skipAt(k, i)`. This leaves i unchanged below k and adds one otherwise.
4. **Size one.** Every index equals zero. The only possible output is f at zero. In reverse, the constant function enumerates the singleton.

For example, removing index 2 from five entries leaves the following correspondence.

| New index | 0 | 1 | 2 | 3 |
| --- | --- | --- | --- | --- |
| Old index | 0 | 1 | 3 | 4 |

The library checks four arithmetic facts about this map. The new index stays within the old bound, skips k, preserves distinctness and reaches every other old index. The AirR proof uses them to show that exactly one **set member** disappears.

## Check the four rules

Keep the declarations in one file. The middle three are helpers. `imageAt` transfers an output across equal indices. `differentIndices` separates the index of a retained element from the removed one. `fromEnumeration` turns an ordinary listing into a bijection by attaching a membership proof to every output. In that proof, `congrArg(|s| s.val, same)` reads the values on both sides of an equality.

`work/counting.airr`

```rust
proof fn nonempty_of_pos_numElts<A: Type>(S: Set<A>, n: Nat)
    requires size: numElts(S, n)
    requires pos: 0 < n
    ensures exists |x: A| member(x, S)
by {
    apply(Exists::elim, size)
    intro(f)
    intro(bij)
    apply(Exists::intro, f(Subtype::mk(0, pos)).val)
    exact(f(Subtype::mk(0, pos)).property)
}

proof fn zero_elts_iff_empty<A: Type>(S: Set<A>)
    ensures numElts(S, 0) <-> !(exists |x: A| member(x, S))
by {
    apply(Iff::intro)
    intro(size)
    intro(any)
    apply(Exists::elim, any)
    intro(x)
    intro(hx)
    apply(Exists::elim, size)
    intro(f)
    intro(bij)
    apply(Exists::elim, And::right(bij, Subtype::mk(x, hx)))
    intro(i)
    intro(hit)
    exact(Nat::not_lt_zero(i.val, i.property))

    intro(empty)
    apply(Exists::intro, |j| False::elim(Nat::not_lt_zero(j.val, j.property)))
    apply(And::intro)
    intro(u)
    intro(v)
    intro(eq)
    apply(False::elim)
    exact(Nat::not_lt_zero(u.val, u.property))
    intro(y)
    apply(False::elim)
    apply(empty)
    exact(Exists::intro(y.val, y.property))
}

proof fn imageAt<A: Type>(I: Set<Nat>, S: Set<A>, f: fn(Subtype<I>) -> Subtype<S>,
    i: Subtype<I>, j: Subtype<I>, x: A)
    requires hx: member(x, S)
    requires same: i.val == j.val
    requires hit: f(j) == Subtype::mk(x, hx)
    ensures f(i).val == x
by {
    eq: i == j := Subtype::ext(same)
    rw(eq)
    exact(congrArg(|t| t.val, hit))
}

proof fn differentIndices<A: Type>(I: Set<Nat>, S: Set<A>, f: fn(Subtype<I>) -> Subtype<S>,
    j: Subtype<I>, k: Subtype<I>, x: A, a: A)
    requires hx: member(x, S)
    requires ha: member(a, S)
    requires hit: f(j) == Subtype::mk(x, hx)
    requires removed: f(k) == Subtype::mk(a, ha)
    requires different: !(x == a)
    ensures !(j.val == k.val)
by {
    intro(same)
    apply(different)
    val: f(j).val == x := congrArg(|t| t.val, hit)
    rw(val.symm())
    exact(imageAt(A, I, S, f, j, k, a, ha, same, removed))
}

proof fn fromEnumeration<A: Type>(I: Set<Nat>, S: Set<A>, g: fn(Subtype<I>) -> A)
    requires maps: forall |i: Subtype<I>| member(g(i), S)
    requires inj: forall |i: Subtype<I>, j: Subtype<I>| g(i) == g(j) -> i == j
    requires onto: forall |x: A| member(x, S) -> exists |i: Subtype<I>| g(i) == x
    ensures equinum(I, S)
by {
    apply(Exists::intro, |i| Subtype::mk(g(i), maps(i)))
    apply(And::intro)
    intro(i)
    intro(j)
    intro(same)
    apply(inj, i, j)
    exact(congrArg(|s| s.val, same))
    intro(y)
    apply(Exists::elim, onto(y.val, y.property))
    intro(k)
    intro(hit)
    apply(Exists::intro, k)
    apply(Subtype::ext)
    exact(hit)
}

proof fn remove_one_numElts<A: Type>(S: Set<A>, n: Nat, a: A)
    requires size: numElts(S, Nat::succ(n))
    requires ha: member(a, S)
    ensures numElts(diff(S, singleton(a)), n)
by {
    apply(Exists::elim, size)
    intro(f)
    intro(bij)
    apply(Exists::elim, And::right(bij, Subtype::mk(a, ha)))
    intro(k)
    intro(removed)
    apply(fromEnumeration, A, initial(n), diff(S, singleton(a)),
        |i| f(Subtype::mk(Nat::skipAt(k.val, i.val), Nat::skipAt_lt(i.property))).val)

    intro(u)
    apply(And::intro)
    exact(f(Subtype::mk(Nat::skipAt(k.val, u.val), Nat::skipAt_lt(u.property))).property)
    intro(bad)
    apply(Nat::skipAt_ne, k.val, u.val)
    exact(congrArg(|t| t.val, And::left(bij,
        Subtype::mk(Nat::skipAt(k.val, u.val), Nat::skipAt_lt(u.property)), k,
        Subtype::ext(Eq::trans(bad, congrArg(|s| s.val, Eq::symm(removed)))))))

    intro(v)
    intro(w)
    intro(same)
    apply(Subtype::ext)
    apply(Nat::skipAt_inj)
    exact(congrArg(|t| t.val, And::left(bij,
        Subtype::mk(Nat::skipAt(k.val, v.val), Nat::skipAt_lt(v.property)),
        Subtype::mk(Nat::skipAt(k.val, w.val), Nat::skipAt_lt(w.property)),
        Subtype::ext(same))))

    intro(x)
    intro(kept)
    hx: member(x, S) := And::left(kept)
    apply(Exists::elim, And::right(bij, Subtype::mk(x, hx)))
    intro(j)
    intro(hit)
    apply(Exists::elim, Nat::skipAt_preimage(k.property, j.property,
        differentIndices(A, initial(Nat::succ(n)), S, f, j, k, x, a,
            hx, ha, hit, removed, And::right(kept))))
    intro(r)
    intro(pre)
    apply(Exists::intro, Subtype::mk(r, And::left(pre)))
    exact(imageAt(A, initial(Nat::succ(n)), S, f,
        Subtype::mk(Nat::skipAt(k.val, r), Nat::skipAt_lt(And::left(pre))),
        j, x, hx, And::right(pre), hit))
}

proof fn one_elt_iff_singleton<A: Type>(S: Set<A>)
    ensures numElts(S, Nat::succ(0)) <-> exists |d: A| S == singleton(d)
by {
    apply(Iff::intro)
    intro(size)
    apply(Exists::elim, size)
    intro(f)
    intro(bij)
    z: 0 < Nat::succ(0) := Nat::zero_lt_succ(0)
    apply(Exists::intro, f(Subtype::mk(0, z)).val)
    apply(Set::ext)
    intro(x)
    apply(Iff::intro)
    intro(hx)
    apply(Exists::elim, And::right(bij, Subtype::mk(x, hx)))
    intro(i)
    intro(hit)
    exact(Eq::symm(imageAt(A, initial(Nat::succ(0)), S, f,
        Subtype::mk(0, z), i, x, hx,
        Eq::symm(Nat::eq_zero_of_le_zero(Nat::le_of_lt_succ(i.property))), hit)))
    intro(same)
    rw(same)
    exact(f(Subtype::mk(0, z)).property)

    intro(single)
    apply(Exists::elim, single)
    intro(d)
    intro(eq)
    rw(eq)
    apply(fromEnumeration, A, initial(Nat::succ(0)), singleton(d), |u| d)
    intro(u)
    exact(Eq::refl(d))
    intro(v)
    intro(w)
    intro(equal)
    apply(Subtype::ext)
    exact(Eq::trans(Nat::eq_zero_of_le_zero(Nat::le_of_lt_succ(v.property)),
        Eq::symm(Nat::eq_zero_of_le_zero(Nat::le_of_lt_succ(w.property)))))
    intro(y)
    intro(hy)
    apply(Exists::intro, Subtype::mk(0, Nat::zero_lt_succ(0)))
    exact(Eq::symm(hy))
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/counting.airr
airr query goal work/counting.airr:104:5 --json
```

The query stops just after introducing k. Its type restricts it to the old range, and the next premise says that f maps k to the member we are removing. Try changing `k.val` to `u.val` in the call to `Nat::skipAt_ne`. The map now skips the wrong position. Restore k as the first argument.

Only `one_elt_iff_singleton` needs compatible mode. Its call to `Set::ext` uses `Quot.sound` and `propext`. You can check the first six declarations in strict mode by ending the file before that theorem.

Next, [use the counting rules in a finite order](20-finite-orders.md).
