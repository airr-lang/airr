# How do I update a divisibility witness?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#witness) · Review [induction](15-induction.md) and [divisibility](07-divisibility.md). The checks run offline. For optional queries use the [practice project settings](05-classical.md#inspect-a-classical-goal).

Exercise 6.1.9a and the natural number version of Example 6.1.2 in Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap6.html) ([book license](https://djvelleman.github.io/HTPIwL/#license)) both ask us to prove divisibility for every n. A useful first question is how much the expression grows from k to k + 1.

## Two divides the square plus the input

Suppose k² + k = 2a. The next expression is larger by 2(k + 1), so the new witness is a + (k + 1).

`work/evenSquare.airr`

```rust
proof fn Exercise_6_1_9a(n: Nat)
    ensures exists |a: Nat| Nat::pow(n, 2) + n == 2 * a
by {
    rw(Nat::pow_two(n))
    induction(n) {
        zero => {
            apply(Exists::intro, 0)
            simp_only()
        },
        succ(k, ih) => {
            apply(Exists::elim, ih)
            intro(a)
            intro(ha)
            apply(Exists::intro, a + Nat::succ(k))
            rw(Nat::mul_succ(Nat::succ(k), k), Nat::succ_mul(k, k), ha)
            rw(Nat::mul_add(2, a, Nat::succ(k)), Nat::two_mul(Nat::succ(k)))
            rw(Nat::add_assoc(2 * a, Nat::succ(k), Nat::succ(k)))
        },
    }
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/evenSquare.airr
airr query goal work/evenSquare.airr:14:13 --json
```

At line 14, `ha` says `k * k + k == 2 * a`. The two successor multiplication rules expose that expression in the new goal. After substituting `ha`, distribute the two on the right and group the last two summands. The report lists `propext` through `Nat.pow_two`.

Try using a as the new witness. It accounts for the old expression only. Restore `a + Nat::succ(k)` so the right side also includes the increase.

## Three divides the cube plus twice the input

The cube grows by three copies of k² + k, plus one. Twice the input grows by two. Together the change is 3(k² + k + 1). If the old witness was a, the next one is a + k² + k + 1.

Keep the four declarations together. The first exposes 3 as a successor for the power rule. The second expands a triple. The third computes the increase in the cube by distributing multiplication and moving the last k next to the first square.

`work/cubeDiv.airr`

```rust
proof fn three()
    ensures 3 == Nat::succ(2)
by {
    simp_only()
}

proof fn triple(t: Nat)
    ensures Nat::succ(2) * t == t + t + t
by {
    rw(Nat::succ_mul(2, t), Nat::two_mul(t))
}

proof fn cubeNext(k: Nat)
    ensures Nat::succ(k) * Nat::succ(k) * Nat::succ(k) ==
        k * k * k + (k * k + k) + (k * k + k) + (k * k + k) + 1
by {
    rw(Nat::mul_succ(Nat::succ(k), k), Nat::succ_mul(k, k))
    rw(Nat::add_mul(k * k + k, Nat::succ(k), Nat::succ(k)))
    rw(Nat::mul_succ(k * k + k, k), Nat::add_mul(k * k, k, k))
    rw(Nat::mul_succ(Nat::succ(k), k), Nat::succ_mul(k, k))
    rw(Nat::add_assoc(k * k * k + k * k + (k * k + k), k * k + k, Nat::succ(k)).symm())
    rw(Nat::succ_eq_add_one(k))
    rw(Nat::add_assoc(k * k * k + k * k + (k * k + k) + (k * k + k), k, 1).symm())
    rw(Nat::add_right_comm(k * k * k + k * k + (k * k + k), k * k + k, k))
    rw(Nat::add_right_comm(k * k * k + k * k, k * k + k, k))
    rw(Nat::add_assoc(k * k * k, k * k, k))
}

proof fn Like_Example_6_1_2(n: Nat)
    ensures exists |a: Nat| Nat::pow(n, 3) + 2 * n == 3 * a
by {
    rw(three, Nat::pow_succ(n, 2), Nat::pow_two(n))
    induction(n) {
        zero => {
            apply(Exists::intro, 0)
            simp_only()
        },
        succ(k, ih) => {
            apply(Exists::elim, ih)
            intro(a)
            intro(ha)
            apply(Exists::intro, Nat::succ(a + (k * k + k)))
            rw(cubeNext(k), Nat::mul_succ(2, k))
            rw(Nat::add_add_add_comm(k * k * k + (k * k + k) + (k * k + k) + (k * k + k),
                1, 2 * k, 2))
            rw(Nat::add_assoc(k * k * k, k * k + k, k * k + k))
            rw(Nat::add_assoc(k * k * k, (k * k + k) + (k * k + k), k * k + k))
            rw(triple(k * k + k).symm())
            rw(Nat::add_right_comm(k * k * k, Nat::succ(2) * (k * k + k), 2 * k), ha)
            rw(Nat::mul_succ(Nat::succ(2), a + (k * k + k)))
            rw(Nat::mul_add(Nat::succ(2), a, k * k + k))
            simp_only()
        },
    }
}
```

```sh
airr check --offline --proof-axioms=lean-compatible --proof-report work/cubeDiv.airr
airr query goal work/cubeDiv.airr:43:13 --json
```

At the query position the witness has already been chosen. Read the remaining steps in three groups.

1. Expand the cube and twice the input. Move the extra one next to the extra two.
2. Collect the three copies of k² + k. Use `triple` backwards. Move twice k next to the old cube and substitute `ha`.
3. Expand three times the new witness. `simp_only()` computes the small constants.

The reports for `three` and `triple` have empty axiom lists. The expansion uses `propext` through `Nat.add_mul`. The main proof also uses `propext`, with a path through `Nat.pow_two`.

Next, [find a minimal element by induction](17-minimal-elements.md).
