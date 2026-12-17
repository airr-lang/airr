# Square the previous value

[Core setup](../README.md#setup) · [Glossary](../glossary.md#nat-and-real) · Review [predecessor recursion](25-factorial.md). The checks run offline. Use the [practice project settings](05-classical.md#inspect-a-classical-goal) for the query.

Start at 2. Square the number each time. The first five terms are 2, 4, 16, 256 and 65536. Exercise 6.3.16 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) asks for a formula.

Write the numbers as powers of two. Their exponents are 1, 2, 4, 8 and 16. This suggests that term n is **2 raised to the power 2ⁿ**, counting from n = 0.

## Prove the exponent rule

We need the natural number version of the exponent law in Example 6.3.2. The book states the law for [a real base](30-real-powers.md). Here the base a is a natural number.

To show that adding exponents multiplies the powers, fix m and induct on n. Raising n by one adds one factor a on each side. Associativity puts the parentheses in the same place.

`work/exponents.airr`

```rust
proof fn addExponents(a: Nat, m: Nat)
    ensures forall |n: Nat|
        Nat::pow(a, m + n) == Nat::pow(a, m) * Nat::pow(a, n)
by {
    intro(n)
    induction(n) {
        zero => {
            rw(Nat::add_zero(m), Nat::pow_zero(a), Nat::mul_one(Nat::pow(a, m)))
        },
        succ(k, ih) => {
            rw(Nat::add_succ(m, k), Nat::pow_succ(a, m + k), ih,
                Nat::pow_succ(a, k), Nat::mul_assoc(Nat::pow(a, m), Nat::pow(a, k), a))
        },
    }
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/exponents.airr
```

## Apply it to the sequence

Both recursive calls use the same predecessor k. The loop computes the previous term once and multiplies that value by itself. In the proof, `nextSquare` exposes the two factors. The induction hypothesis replaces both. Doubling the exponent gives the sum needed by `addExponents`.

`work/squaring.part`

```rust
fn seq_6_3_16(n: Nat) -> Nat {
    match n {
        Nat::zero => 2,
        Nat::succ(k) => seq_6_3_16(k) * seq_6_3_16(k),
    }
}

const assert seq_6_3_16(4) == 65536

proof fn firstSquare()
    ensures seq_6_3_16(0) == 2
{ Eq::refl(2) }

proof fn nextSquare(k: Nat)
    ensures seq_6_3_16(Nat::succ(k)) == seq_6_3_16(k) * seq_6_3_16(k)
{ Eq::refl(seq_6_3_16(k) * seq_6_3_16(k)) }

proof fn Exercise_6_3_16()
    ensures forall |n: Nat| seq_6_3_16(n) == Nat::pow(2, Nat::pow(2, n))
by {
    intro(n)
    induction(n) {
        zero => {
            rw(firstSquare, Nat::pow_zero(2), Nat::pow_one(2))
        },
        succ(k, ih) => {
            rw(nextSquare(k), ih, Nat::pow_succ(2, k), Nat::mul_two(Nat::pow(2, k)))
            rw(addExponents(2, Nat::pow(2, k), Nat::pow(2, k)))
        },
    }
}
```

End both files with a newline before combining them.

```sh
cat work/exponents.airr work/squaring.part > work/squares.airr
airr check --offline --proof-axioms=lean-compatible --proof-report work/squares.airr
airr query goal work/squares.airr:43:13 --json
```

At line 43 the left side is a power multiplied by itself. On the right, the exponent is `Nat::pow(2, k) + Nat::pow(2, k)`. Try replacing the last argument to `addExponents` with k. The rewrite needs an exact match for both summands. Restore `Nat::pow(2, k)`.

The two computation rules use no axioms. The exponent rule and the final proof use `propext` through Lean's `Nat.mul_assoc`.

Next, [find where the factorial catches up with any fixed base](27-factorial-growth.md).
