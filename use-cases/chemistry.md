# Chemistry · Which coefficients balance the equation?

[Use cases](README.md) · [Core setup](README.md#setup) · [Reading AirR](README.md#reading-airr)

Write the equation for water as `h H₂ + o O₂ → w H₂O`. The lowercase letters are *coefficients*. They count molecules of hydrogen, oxygen and water. The small subscript in `H₂` counts atoms in one molecule. So `3 H₂` means three molecules containing six hydrogen atoms in all.

## Which atom went missing?

| Coefficients `(h, o, w)` | Hydrogen atoms, left and right | Oxygen atoms, left and right | Balanced? |
| --- | --- | --- | --- |
| `(1, 1, 1)` | 2 and 2 | 2 and 1 | No |
| `(1, 1, 2)` | 2 and 4 | 2 and 2 | No |
| `(2, 1, 2)` | 4 and 4 | 2 and 2 | Yes |
| `(4, 2, 4)` | 8 and 8 | 4 and 4 | Yes |

Fixing oxygen in the second row disturbed hydrogen. We need both equalities at once.

## Can one rule describe every solution?

Read `-> bool` as a yes-or-no answer. The function returns `true` when both atom counts match. In the body, `==` tests equality and `&&` means both tests must pass.

The `requires` lines allow each coefficient to range from 1 to 1,000. In an `ensures` line, read `A implies B` as “if A holds, B must hold.” For example, `result implies h == w` says that whenever the function accepts a row, its hydrogen and water coefficients must agree. To prove the rule works in both directions we need a second implication.

`work/chemistry.airr`

```rust
fn balanced(h: i64, o: i64, w: i64) -> bool
    requires 1 <= h && h <= 1000
    requires 1 <= o && o <= 1000
    requires 1 <= w && w <= 1000
    // Every accepted row must have the right proportions.
    ensures result implies h == w && w == 2 * o
    // Every allowed row with those proportions must pass.
    ensures (h == w && w == 2 * o) implies result
    ensures result implies h >= 2 && w >= 2
{
    // Compare hydrogen atoms first, then oxygen atoms.
    2 * h == 2 * w && 2 * o == w
}

print(balanced(1, 1, 1))
print(balanced(1, 1, 2))
print(balanced(2, 1, 2))
print(balanced(4, 2, 4))
```

```sh
airr check --offline --vc=native --vc-report work/chemistry.airr
airr run --offline work/chemistry.airr
```

```text
false
false
true
true
```

Read the first two promises in opposite directions.

1. If the function accepts, equal hydrogen counts give `h = w` and equal oxygen counts give `w = 2o`. Every accepted triple has the form `(2o, o, 2o)`.
2. If the triple has that form, the function must accept it. This rules out a checker that rejects everything.

## Why is the smallest positive solution 2, 1, 2?

The input requires at least one oxygen molecule. The final promise gives lower bounds of two for hydrogen and water. The third row reaches all three bounds together. The fourth row shows why balance alone leaves a choice of scale.

## Would checking hydrogen alone work?

Remove `&& 2 * o == w` from the body and rerun the check. The first row now passes the function even though an oxygen atom is missing on the right. AirR rejects the first implication. Restore the oxygen count.

The proof checks conservation for the given molecular formulas. It does not predict whether a reaction occurs.
