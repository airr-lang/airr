# Sum the squares of odd numbers

[Core setup](../README.md#setup) · [Glossary](../glossary.md#tactic) · Review [induction](15-induction.md) and [recursion](25-factorial.md). The check runs offline. Use the [practice project settings](05-classical.md#inspect-a-classical-goal) for the query.

Exercise 6.3.4 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) adds the squares of 1, 3, 5 and so on through 2n + 1. The sum includes both endpoints. Call it S(n). The goal is

```text
3 S(n) = (n + 1)(2n + 1)(2n + 3).
```

At n = 2 there are three terms. We get 1 + 9 + 25 = 35, and 3 × 35 = 3 × 5 × 7. The program checks this sum at compile time.

## Keep the common factor

At the step from k to k + 1, let u = k + 1, a = 2k + 1 and b = a + 2. The new term is b². Substituting the induction hypothesis gives a common factor b.

```text
3 S(k + 1) = u a b + 3 b²
           = (u a + 3 b) b
           = (u + 1)(b + 2) b.
```

Only the last change needs an idea. Since b = 2u + 1, twice b is 2u + 2(u + 1). Combine the first 2u with u a to get u b. There is still one b left from the original three, giving (u + 1)b. The remaining 2(u + 1) supplies the final +2 inside the parentheses.

The proof separates this calculation into `twiceOdd`, `combineOdd` and `finishOdd`. The two equations for the recursive sum come directly from the definition.

`work/odd.airr`

```rust
fn oddSum(n: Nat) -> Nat {
    match n {
        Nat::zero => 1,
        Nat::succ(k) => oddSum(k) + (2 * Nat::succ(k) + 1) * (2 * Nat::succ(k) + 1),
    }
}

const assert oddSum(2) == 35

proof fn firstOdd()
    ensures oddSum(0) == 1
{ Eq::refl(1) }

proof fn nextOdd(k: Nat)
    ensures oddSum(Nat::succ(k)) ==
        oddSum(k) + (2 * Nat::succ(k) + 1) * (2 * Nat::succ(k) + 1)
{ Eq::refl(oddSum(Nat::succ(k))) }

proof fn nextFactor(k: Nat)
    ensures 2 * Nat::succ(k) + 1 == 2 * k + 3
by {
    rw(Nat::mul_succ(2, k), Nat::add_assoc(2 * k, 2, 1))
    simp_only()
}

proof fn twoApart(k: Nat)
    ensures 2 * k + 3 == 2 * k + 1 + 2
by {
    rw(Nat::add_assoc(2 * k, 1, 2))
    simp_only()
}

proof fn threeAsSucc()
    ensures 3 == Nat::succ(2)
by { simp_only() }

proof fn twiceOdd(u: Nat, b: Nat)
    requires odd: b == 2 * u + 1
    ensures 2 * b == u * 2 + Nat::succ(u) * 2
by {
    rw(odd, Nat::mul_comm(u, 2), Nat::mul_comm(Nat::succ(u), 2))
    rw(Nat::mul_succ(2, u), Nat::add_assoc(2 * u, 2 * u, 2).symm())
    rw(Nat::mul_add(2, 2 * u, 1), Nat::mul_one(2), Nat::two_mul(2 * u))
}

proof fn combineOdd(u: Nat, a: Nat, b: Nat)
    requires next: a + 2 == b
    requires odd: b == 2 * u + 1
    ensures u * a + 3 * b == Nat::succ(u) * (b + 2)
by {
    rw(threeAsSucc, Nat::succ_mul(2, b), twiceOdd(u, b, odd))
    rw(Nat::add_right_comm(u * 2, Nat::succ(u) * 2, b))
    rw(Nat::add_assoc(u * a, u * 2 + b, Nat::succ(u) * 2).symm())
    rw(Nat::add_assoc(u * a, u * 2, b).symm(), Nat::mul_add(u, a, 2).symm())
    rw(next, Nat::succ_mul(u, b).symm(), Nat::mul_add(Nat::succ(u), b, 2).symm())
}

proof fn finishOdd(u: Nat, a: Nat, b: Nat)
    requires next: a + 2 == b
    requires odd: b == 2 * u + 1
    ensures u * a * b + 3 * (b * b) == Nat::succ(u) * b * (b + 2)
by {
    rw(Nat::mul_assoc(3, b, b).symm())
    rw(Nat::add_mul(u * a, 3 * b, b).symm(), combineOdd(u, a, b, next, odd))
    rw(Nat::mul_assoc(Nat::succ(u), b + 2, b), Nat::mul_comm(b + 2, b))
    rw(Nat::mul_assoc(Nat::succ(u), b, b + 2))
}

proof fn Exercise_6_3_4()
    ensures forall |n: Nat| 3 * oddSum(n) == (n + 1) * (2 * n + 1) * (2 * n + 3)
by {
    intro(n)
    induction(n) {
        zero => {
            rw(firstOdd)
            simp_only()
        },
        succ(k, ih) => {
            rw(nextOdd(k), Nat::mul_add(3, oddSum(k),
                (2 * Nat::succ(k) + 1) * (2 * Nat::succ(k) + 1)), ih)
            rw(nextFactor(k).symm(), Nat::succ_eq_add_one(k).symm())
            rw(Nat::succ_eq_add_one(Nat::succ(k)).symm(), twoApart(Nat::succ(k)))
            apply(finishOdd, Nat::succ(k), 2 * k + 1, 2 * Nat::succ(k) + 1)
            rw(twoApart(k).symm(), nextFactor(k))
            exact(Eq::refl(2 * Nat::succ(k) + 1))
        },
    }
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/odd.airr
airr query goal work/odd.airr:83:13 --json
```

At line 83 look for the repeated factor `2 * Nat::succ(k) + 1`. The smaller sum has disappeared. Try swapping the last two arguments to `finishOdd`. The product in the goal will no longer match. Restore a first and b second.

The first seven proofs need no axioms. The last two use `propext` through Lean's arithmetic lemmas.

Next, [reason about exact real numbers](29-real-numbers.md).
