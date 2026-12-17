# Compare factorials with any fixed base

[Core setup](../README.md#setup) · [Glossary](../glossary.md#induction) · Keep `work/factorial.airr` and `work/exponents.airr` from the last two pages. The check runs offline. Use the [practice project settings](05-classical.md#inspect-a-classical-goal) for queries.

For a fixed natural number k, how far must we go before n! is at least kⁿ? Exercises 6.3.13a and 6.3.13b in Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) give a sufficient starting point, **2k²**. It need not be the earliest one. For k = 2 this gives 8, though [the previous bound](25-factorial.md) already works at 4.

## Get to the starting point

1. Prove `fact_pos`. The factorial starts at 1. Multiplying by a positive natural number cannot decrease it.
2. Start the factorial at k² and take n steps. Each new factor is at least k². By induction, (k² + n)! is at least k²ⁿ. This also covers k = 0.
3. Put n = k² in this result. The factorial is now taken at k² + k², exactly the starting point for part b.

## Continue from there

The lemma `afterStart` works from any index m where k ≤ m and kᵐ ≤ m!. Induct on the distance d from m. On the next step the power gains a factor k and the factorial gains the factor m + d + 1, which is at least k.

In part b, `Nat::exists_eq_add_of_le(lower)` turns the given lower bound into a distance d. Once we supply d and the bound `reachStart(k)`, only the comparison at the starting point remains.

`work/growth.part`

```rust
proof fn factZero()
    ensures fact(0) == 1
{ Eq::refl(1) }

proof fn fact_pos()
    ensures forall |n: Nat| 1 <= fact(n)
by {
    intro(n)
    induction(n) {
        zero => {
            rw(factZero)
            exact(Nat::le_refl(1))
        },
        succ(k, ih) => {
            rw(factSucc(k))
            exact(Nat::le_trans(ih, Nat::le_mul_of_pos_left(fact(k), Nat::zero_lt_succ(k))))
        },
    }
}

proof fn Exercise_6_3_13a(k: Nat)
    ensures forall |n: Nat| Nat::pow(k, 2 * n) <= fact(Nat::pow(k, 2) + n)
by {
    intro(n)
    induction(n) {
        zero => {
            rw(Nat::mul_zero(2), Nat::pow_zero(k), Nat::add_zero(Nat::pow(k, 2)))
            exact(fact_pos(Nat::pow(k, 2)))
        },
        succ(t, ih) => {
            rw(Nat::mul_succ(2, t), addExponents(k, 2 * t, 2))
            rw(Nat::add_succ(Nat::pow(k, 2), t), factSucc(Nat::pow(k, 2) + t))
            rw(Nat::mul_comm(Nat::succ(Nat::pow(k, 2) + t), fact(Nat::pow(k, 2) + t)))
            exact(Nat::mul_le_mul(ih, Nat::le_succ_of_le(Nat::le_add_right(Nat::pow(k, 2), t))))
        },
    }
}

proof fn factDouble(m: Nat)
    ensures fact(2 * m) == fact(m + m)
by { rw(Nat::two_mul(m)) }

proof fn reachStart(k: Nat)
    ensures k <= 2 * Nat::pow(k, 2)
by {
    rw(Nat::two_mul(Nat::pow(k, 2)), Nat::pow_two(k))
    exact(Nat::le_trans(Nat::le_mul_self(k), Nat::le_add_right(k * k, k * k)))
}

proof fn afterStart(k: Nat, m: Nat, d: Nat)
    requires enough: k <= m
    requires base: Nat::pow(k, m) <= fact(m)
    ensures Nat::pow(k, m + d) <= fact(m + d)
by {
    induction(d) {
        zero => {
            rw(Nat::add_zero(m))
            exact(base)
        },
        succ(t, ih) => {
            rw(Nat::add_succ(m, t), factSucc(m + t), Nat::pow_succ(k, m + t))
            rw(Nat::mul_comm(Nat::succ(m + t), fact(m + t)))
            exact(Nat::mul_le_mul(ih, Nat::le_succ_of_le(Nat::le_trans(enough, Nat::le_add_right(m, t)))))
        },
    }
}

proof fn Exercise_6_3_13b(k: Nat)
    ensures forall |n: Nat| 2 * Nat::pow(k, 2) <= n -> Nat::pow(k, n) <= fact(n)
by {
    intro(n)
    intro(lower)
    apply(Exists::elim, Nat::exists_eq_add_of_le(lower))
    intro(d)
    intro(same)
    rw(same)
    apply(afterStart, k, 2 * Nat::pow(k, 2), d, reachStart(k))
    rw(factDouble(Nat::pow(k, 2)))
    exact(Exercise_6_3_13a(k, Nat::pow(k, 2)))
}
```

End each file with a newline. Combine all three files in the order shown.

```sh
cat work/factorial.airr work/exponents.airr work/growth.part > work/growth.airr
airr check --offline --proof-axioms=lean-compatible --proof-report work/growth.airr
airr query goal work/growth.airr:130:13 --json
airr query goal work/growth.airr:175:5 --json
```

At line 130 the induction hypothesis compares the first factors. Compare the second factors with `Nat::le_succ_of_le`. At line 175, look for `fact((Nat::pow(k, 2) + Nat::pow(k, 2)))` on the right. Try passing k as the last argument to `Exercise_6_3_13a`. This would only advance k steps. Restore `Nat::pow(k, 2)`.

Of the new proofs, `reachStart` and the two exercise results use `propext`. The other four have empty axiom lists.

Next, [sum the squares of the first odd numbers](28-odd-squares.md).
