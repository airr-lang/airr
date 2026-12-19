# How do you carry a membership proof?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#subtype) · Review [sets](04-sets.md) and [function witnesses](14-function-witnesses.md). All five checks run offline in strict mode with an empty `used` list.

Chapter 8 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap8.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) counts a set by numbering its members. A function that numbers the members of S needs a way to accept only inputs in S. Write `Subtype<S>` for the type of such inputs. Here S is an earlier set parameter or a set bound by a quantifier.

For natural indices, `Subtype<initial(n)>` uses a named `Nat` bound.
An index `i` carries `i.property: i.val < n`. See the [window example](../topics/airr-math.md#carry-a-window-bound-with-the-index)
for converting both kinds of quantifier.

## Pack a value

With `x: A` and `hx: member(x, S)`, the expression `Subtype::mk(x, hx)` gives a value of type `Subtype<S>`. Use it as the witness. Reading the value back gives x, so reflexivity closes the goal.

`work/includeMember.airr`

```rust
proof fn includeMember<A: Type>(S: Set<A>, x: A)
    requires hx: member(x, S)
    ensures exists |s: Subtype<S>| s.val == x
by {
    apply(Exists::intro, Subtype::mk(x, hx))
    exact(Eq::refl(x))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/includeMember.airr
```

Try giving `x` alone to `Exists::intro`. AirR expects `Subtype<S>` and gets A. Restore `Subtype::mk(x, hx)`. Evidence for another set or another element will also fail.

In a proof, you can name the predicate with `Subtype::mk(p = S, x, hx)`. If your current goal is `Subtype<S>`, `apply(Subtype::mk, x)` leaves the goal `member(x, S)`.

In a statement, use the positional form `Subtype::mk(x, hx)`.

`work/valmk.airr`

```rust
proof fn valmk<A: Type>(S: Set<A>, x: A)
    requires hx: member(x, S)
    ensures Subtype::mk(x, hx).val == x
by { exact(Eq::refl(x)) }
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/valmk.airr
```

## Unpack a member

`work/readMember.airr`

```rust
proof fn readMember<A: Type>(S: Set<A>, s: Subtype<S>)
    ensures member(s.val, S)
by {
    exact(s.property)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/readMember.airr
airr query goal work/readMember.airr:4:5 --json
```

The query shows `s: Subtype<S>` among the locals. The goal is `member(s.val, S)`. The field `s.val` gives the element and `s.property` proves that exact goal.

## Compare two members

Two members of the same subtype are equal when their underlying values are equal. Apply `Subtype::ext` to ask for just that equality.

`work/sameMember.airr`

```rust
proof fn sameMember<A: Type>(S: Set<A>, s: Subtype<S>, t: Subtype<S>)
    requires same: s.val == t.val
    ensures s == t
by {
    apply(Subtype::ext)
    exact(same)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/sameMember.airr
airr query goal work/sameMember.airr:6:5 --json
```

At line 6 the goal is `s.val == t.val`. The two membership proofs need no comparison.

## Pass a member through a function

If S has a member and f takes members of S to members of T, then T has a member. Extract a witness and evidence from `source`, feed them to f together and unpack the result.

`work/transport.airr`

```rust
proof fn transport<A: Type, B: Type>(S: Set<A>, T: Set<B>, f: fn(Subtype<S>) -> Subtype<T>)
    requires source: exists |x: A| member(x, S)
    ensures exists |y: B| member(y, T)
by {
    apply(Exists::elim, source)
    intro(x)
    intro(hx)
    apply(Exists::intro, f(Subtype::mk(x, hx)).val)
    exact(f(Subtype::mk(x, hx)).property)
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/transport.airr
```

Next, [count a set by a bijection](19-counting.md).
