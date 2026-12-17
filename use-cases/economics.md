# Economics · Can bread get dearer while a price index stays flat?

[Use cases](README.md) · [Core setup](README.md#setup) · [Reading AirR](README.md#reading-airr)

A household buys two loaves and one carton of milk each week. A loaf used to cost 3 units and milk cost 4, so the basket cost 10. Set the index to 100 for that week. Bread now costs 4. What milk price would keep the index at 100?

## How much weight does each price carry?

An index of 120 means the basket costs 20% more than in the base week. To get the index, multiply the new basket cost by 100 and divide by the original cost of 10. Here that simplifies to multiplying by 10. For example, two loaves at 4 and milk at 4 cost 12, giving an index of 120.

The first function uses two ways to get the same answer. Its body prices the basket. Its `ensures` clause starts at 100 and adds the effect of each price change. A one-unit rise in bread affects two loaves, so it adds 20 points. The same rise in milk adds 10.

Read `i64` as a signed integer. The `requires` lines restrict each price to whole units from 0 to 1,000. The name `result` in a promise refers to the value returned by the last expression in the function.

`work/economics.airr`

```rust
fn index(bread: i64, milk: i64) -> i64
    requires 0 <= bread && bread <= 1000
    requires 0 <= milk && milk <= 1000
    ensures result == 100 + 20 * (bread - 3) + 10 * (milk - 4)
    ensures 0 <= result && result <= 30000
{
    // The basket holds two loaves but only one carton.
    basket := 2 * bread + milk
    10 * basket
}

// Find the highest whole-unit milk price the original budget can cover.
fn milk_limit(bread: i64) -> i64
    requires 0 <= bread && bread <= 5
    ensures result >= 0
    ensures 2 * bread + result <= 10
    ensures 2 * bread + result + 1 > 10
{
    10 - 2 * bread
}

print(index(3, 4))
print(index(4, 4))
print(index(3, 5))
// First find the milk price, then check the index at that price.
print(milk_limit(4))
print(index(4, 2))
```

```sh
airr check --offline --vc=native --vc-report work/economics.airr
airr run --offline work/economics.airr
```

```text
100
120
110
2
100
```

| Bread | Milk | Basket | Index | What changed |
| --- | --- | --- | --- | --- |
| 3 | 4 | 10 | 100 | Base week |
| 4 | 4 | 12 | 120 | Bread alone rose |
| 3 | 5 | 11 | 110 | Milk alone rose |
| 4 | 2 | 10 | 100 | Cheaper milk offset dearer bread |

## How do we know 2 is the largest affordable price?

The fourth output comes from `milk_limit(4)`. For every admitted bread price the returned milk price fits the original budget. Raising it by one exceeds the budget. With integer prices these two inequalities establish the maximum.

At a bread price of 5 the two loaves use the full budget. At 6 even free milk cannot make the basket affordable. That explains the second function's tighter precondition.

## Would the wrong basket still look reasonable?

Replace `2 * bread + milk` with `bread + 2 * milk` and recheck. The range still holds. The change-from-base equation fails. At the original prices the new expression produces 110. Restore the quantities.

This is a fixed basket. A different household or a switch to fewer loaves changes the weights and calls for a new contract.
