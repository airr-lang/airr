# What changes in the successor case?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#induction) · Review [existence proofs](03-quantifiers.md). All checks run offline. The optional goal queries on this page use strict mode.

Every natural number is either zero or the successor of some k. Write `Nat::succ(k)` for that successor. Use `cases(n)` to check the two forms independently. Use `induction(n)` when the step for k + 1 needs a proof for k.

These examples follow section 6.1 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)).

## Find a predecessor

The book's `nonzero_is_successor` says that every nonzero natural number has a predecessor. Split the number before introducing the assumption so the two branches receive different assumptions.

`work/predecessor.airr`

```rust
proof fn nonzero_is_successor(n: Nat)
    ensures !(n == 0) -> exists |m: Nat| n == m + 1
by {
    cases(n) {
        zero => {
            intro(nonzero)
            apply(False::elim)
            exact(nonzero(Eq::refl(0)))
        },
        succ(k) => {
            intro(nonzero)
            apply(Exists::intro, k)
            exact(Nat::succ_eq_add_one(k))
        },
    }
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/predecessor.airr
airr query goal work/predecessor.airr:12:13 --json
```

In the zero branch, the assumption rules out `0 == 0`. In the successor branch, the query shows `exists |m: Nat| Nat::succ(k) == (m + 1)`. The branch already supplies the witness k.

## Add powers of two

Write `Nat::pow(2, n)` for 2 raised to n. Raising the exponent by one doubles the result.

`work/natPow.airr`

```rust
proof fn powers(n: Nat)
    ensures Nat::pow(2, Nat::succ(n)) == Nat::pow(2, n) + Nat::pow(2, n)
by { rw(Nat::pow_succ(2, n), Nat::mul_two(Nat::pow(2, n))) }
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/natPow.airr
```

The sum 1 + 2 + 4 + 8 is 15. Add one to get the next power of two. We will prove the pattern for every last index n, including zero.

`Nat::sum_from_zero(f, n)` includes both endpoints. At zero its value is f(0). At the next index it adds one new term to the old sum. Use `Nat::pow(2)` for the function that maps i to the i-th power of two.

`work/geometric.airr`

```rust
proof fn Like_Example_6_1_1(n: Nat)
    ensures Nat::sum_from_zero(Nat::pow(2), n) + 1 == Nat::pow(2, Nat::succ(n))
by {
    induction(n) {
        zero => {
            rw(Nat::sum_from_zero_base(Nat::pow(2)),
                Nat::pow_succ(2, 0), Nat::pow_zero(2), Nat::mul_two(1))
        },
        succ(k, ih) => {
            rw(Nat::sum_from_zero_step(Nat::pow(2), k))
            rw(Nat::add_right_comm(Nat::sum_from_zero(Nat::pow(2), k),
                Nat::pow(2, Nat::succ(k)), 1))
            rw(ih, Nat::pow_succ(2, Nat::succ(k)), Nat::mul_two(Nat::pow(2, Nat::succ(k))))
        },
    }
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/geometric.airr
airr query goal work/geometric.airr:13:13 --json
```

At line 13, `ih` says that the old sum plus one equals the new term. The preceding rewrite moved the one next to the old sum. Now `rw(ih)` gives two copies of the new term. The last two rules double it.

Try removing the `Nat::add_right_comm` step. The new term separates the old sum and the one, so the checker cannot find the left side of `ih`. Restore the step to expose the pattern. All three proofs so far use no axioms.

## Prove that every natural number is even or odd

An even number is twice a witness. An odd number is one more than twice a witness. Exercise 6.1.16a1 asks for one of these descriptions for each n.

`work/evenOrOdd.airr`

```rust
proof fn Exercise_6_1_16a1(n: Nat)
    ensures (exists |a: Nat| n == 2 * a) || exists |b: Nat| n == Nat::succ(2 * b)
by {
    induction(n) {
        zero => {
            apply(Or::inl)
            apply(Exists::intro, 0)
            simp_only()
        },
        succ(k, ih) => {
            apply(Or::elim, ih)
            intro(even)
            apply(Exists::elim, even)
            intro(a)
            intro(ha)
            apply(Or::inr)
            apply(Exists::intro, a)
            rw(ha)
            intro(odd)
            apply(Exists::elim, odd)
            intro(b)
            intro(hb)
            apply(Or::inl)
            apply(Exists::intro, Nat::succ(b))
            rw(hb, Nat::mul_succ(2, b))
            rw(Nat::succ_eq_add_one(Nat::succ(2 * b)), Nat::succ_eq_add_one(2 * b))
            rw(Nat::add_assoc(2 * b, 1, 1))
            simp_only()
        },
    }
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/evenOrOdd.airr
airr query goal work/evenOrOdd.airr:11:13 --json
```

At the query position, `ih` is a disjunction about k. The goal is the corresponding disjunction about its successor. If k is twice a, keep a and choose the odd branch. If k is one more than twice b, choose the even branch and use b + 1. The final simplification computes 1 + 1.

## Rule out both descriptions at once

For Exercise 6.1.16a2, suppose k + 1 has both descriptions. Removing the successor from the odd equation makes k even. To make k odd, split the even witness a into zero and a successor. Zero would make k + 1 equal zero. If a is t + 1, removing one successor leaves k equal to twice t plus one. This contradicts the induction hypothesis.

`work/notBoth.airr`

```rust
proof fn addTwo(t: Nat)
    ensures t + 2 == Nat::succ(Nat::succ(t))
by {
    rw(Nat::succ_eq_add_one(Nat::succ(t)), Nat::succ_eq_add_one(t))
    rw(Nat::add_assoc(t, 1, 1))
    simp_only()
}

proof fn Exercise_6_1_16a2(n: Nat)
    ensures !((exists |a: Nat| n == 2 * a) && exists |b: Nat| n == Nat::succ(2 * b))
by {
    induction(n) {
        zero => {
            intro(pair)
            apply(Exists::elim, And::right(pair))
            intro(b)
            intro(hb)
            exact(Nat::succ_ne_zero(2 * b, Eq::symm(hb)))
        },
        succ(k, ih) => {
            intro(pair)
            apply(Exists::elim, And::right(pair))
            intro(b)
            intro(hb)
            even: k == 2 * b := Nat::succ::inj(hb)
            apply(Exists::elim, And::left(pair))
            intro(a)
            cases(a) {
                zero => {
                    rw(Nat::mul_zero(2))
                    intro(bad)
                    exact(Nat::succ_ne_zero(k, bad))
                },
                succ(t) => {
                    rw(Nat::mul_succ(2, t), addTwo(2 * t))
                    intro(ha)
                    apply(ih)
                    apply(And::intro)
                    exact(Exists::intro(b, even))
                    apply(Exists::intro, t)
                    exact(Nat::succ::inj(ha))
                },
            }
        },
    }
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/notBoth.airr
```

The helper `addTwo` needs no axioms. The main proof uses `propext` through Lean's `Nat.succ_ne_zero`. The inner `cases(a)` creates no new induction hypothesis.

Next, [build a divisibility witness from the induction hypothesis](16-inductive-divisibility.md).
