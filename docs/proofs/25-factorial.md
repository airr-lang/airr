# Use a recursive function in a proof

[Core setup](../README.md#setup) · [Glossary](../glossary.md#induction) · Review [induction](15-induction.md). All checks on this page run offline in strict mode.

Example 6.3.1 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) asks when the factorial overtakes powers of two. At 3 it still trails, with 6 against 8. At 4 it leads, with 24 against 16. Prove that the lead lasts for **every** natural number from 4 on.

## Compute and prove with one definition

The zero branch of `fact` gives 1. In the successor branch `k` is the predecessor of the input. The recursive call `fact(k)` therefore has a smaller argument. At runtime a loop starts at 1 and multiplies by each successive factor. In the proof, `Nat.rec` supplies the previous result. The kernel checks the two equations from that definition.

This form works for a pure function from `Nat` to `Nat` with a literal or zero base. The step can use the input, its predecessor, natural literals, successors, addition and multiplication. You can write `n * fact(k)` because `n` equals `Nat::succ(k)` in this branch. Every recursive call must take `k`. Calling `fact(n)` would repeat the same problem forever.

## Start the induction at four

Use `factFour` and `powFour` to compute the two sides. To see the strict inequality, write 24 as 16 plus the positive number `Nat::succ(7)`.

The helper `grow` handles a single step. Suppose the factorial already leads at k. At the next index the power doubles and the factorial is multiplied by k + 1. First replace the factor 2 by k + 1, which cannot decrease the product. Then use the lead at k, multiplying both sides by the positive k + 1.

AirR's `induction(n)` starts at zero. Put the lower bound **inside** the goal so the induction hypothesis also carries that condition. In the successor branch, either 4 is strictly below k + 1 and we can use the hypothesis at k, or k + 1 is exactly 4 and `startFour` finishes the proof.

`work/factorial.airr`

```rust
fn fact(n: Nat) -> Nat {
    match n {
        Nat::zero => 1,
        Nat::succ(k) => Nat::succ(k) * fact(k),
    }
}

const assert fact(4) == 24
print(fact(4))

proof fn factFour()
    ensures fact(4) == 24
{ Eq::refl(24) }

proof fn factSucc(k: Nat)
    ensures fact(Nat::succ(k)) == Nat::succ(k) * fact(k)
{ Eq::refl(Nat::succ(k) * fact(k)) }

proof fn powFour()
    ensures Nat::pow(2, 4) == 16
by { simp_only() }

proof fn twentyFour()
    ensures 24 == 16 + Nat::succ(7)
by { simp_only() }

proof fn startFour()
    ensures Nat::pow(2, 4) < fact(4)
by {
    rw(powFour, factFour, twentyFour)
    exact(Nat::lt_add_of_pos_right(Nat::zero_lt_succ(7)))
}

proof fn fourIsSum()
    ensures 4 == 2 + 2
by { simp_only() }

proof fn twoFour()
    ensures 2 <= 4
by {
    rw(fourIsSum)
    exact(Nat::le_add_right(2, 2))
}

proof fn fourIsSucc()
    ensures 4 == Nat::succ(3)
by { simp_only() }

proof fn grow(k: Nat)
    requires large: 2 <= Nat::succ(k)
    requires ih: Nat::pow(2, k) < fact(k)
    ensures Nat::pow(2, Nat::succ(k)) < fact(Nat::succ(k))
by {
    rw(factSucc(k), Nat::pow_succ(2, k), Nat::mul_comm(Nat::pow(2, k), 2))
    exact(Nat::lt_of_le_of_lt(Nat::mul_le_mul_right(Nat::pow(2, k), large),
        Nat::mul_lt_mul_of_pos_left(ih, Nat::zero_lt_succ(k))))
}

proof fn Example_6_3_1()
    ensures forall |n: Nat| 4 <= n -> Nat::pow(2, n) < fact(n)
by {
    intro(n)
    induction(n) {
        zero => {
            intro(large)
            apply(False::elim)
            apply(Nat::not_succ_le_zero, 3)
            rw(fourIsSucc.symm())
            exact(large)
        },
        succ(k, ih) => {
            intro(bound)
            apply(Or::elim, Nat::lt_or_eq_of_le(bound))
            intro(above)
            exact(grow(k, Nat::le_trans(twoFour, bound), ih(Nat::le_of_lt_succ(above))))
            intro(same)
            rw(same.symm())
            exact(startFour)
        },
    }
}
```

```sh
airr run --offline work/factorial.airr
airr check --offline --proof-axioms=airr-strict --proof-report work/factorial.airr
airr query goal work/factorial.airr:55:5 --json
airr query goal work/factorial.airr:75:13 --json
```

The program prints `24`. All ten proofs report empty axiom lists. At line 55 the goal is `(2 * Nat::pow(2, k)) < (Nat::succ(k) * fact(k))`. At line 75 the hypothesis `ih` requires `4 <= k`. The branch supplies `4 < Nat::succ(k)`, so `Nat::le_of_lt_succ(above)` gives exactly what is needed.

Try replacing `fact(k)` in the definition with `fact(n)`. The checker rejects the recursive call. Restore the predecessor, then change the factor to `k`. This still terminates, but already the first multiplication produces zero. The compile-time assertion catches the change. Restore `Nat::succ(k)`.

Next, [find a formula for repeated squaring](26-squaring.md).
