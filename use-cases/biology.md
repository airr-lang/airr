# Biology · Did the observer see no birds or stay home?

[Use cases](README.md) · [Core setup](README.md#setup) · [Reading AirR](README.md#reading-airr)

A bird survey schedules three morning visits of equal length. On Monday the observer sees no birds. On Tuesday nobody visits. On Wednesday the observer counts four birds. What was the mean count per visit?

## Which days belong in the denominator?

A field notebook uses `-1` for a missed visit and a nonnegative integer for a completed visit. Translate each record into two contributions before adding anything up.

| Day | Record | Birds added | Visits added |
| --- | --- | --- | --- |
| Monday | 0 | 0 | 1 |
| Tuesday | -1 | 0 | 0 |
| Wednesday | 4 | 4 | 1 |

Monday and Tuesday contribute the same number of birds. Only one contributes a visit.

Read each `if` as a choice between two values. In `visits(0)` the test `count < 0` is false, so the `else` branch returns 1. In `birds(0)` the same branch returns the count itself, 0.

The `ensures` lines describe the rules for every record. Read `implies` as “if … then”, `&&` as “and” and `||` as “or”. For example, `count >= 0 implies result == 1` says that any recorded count, even zero, adds one visit.

`work/biology.airr`

```rust
fn visits(count: i64) -> i64
    requires count >= -1
    ensures 0 <= result && result <= 1
    ensures count == -1 implies result == 0
    ensures count >= 0 implies result == 1
{
    // Only the missed visit drops out of the denominator.
    if count < 0 { 0 } else { 1 }
}

fn birds(count: i64) -> i64
    requires count >= -1
    ensures result >= 0
    ensures result == count || (count == -1 && result == 0)
{
    // A missed visit must never subtract a bird from the total.
    if count < 0 { 0 } else { count }
}

// Each sum follows the notebook from Monday to Wednesday.
days := visits(0) + visits(-1) + visits(4)
total := birds(0) + birds(-1) + birds(4)
print((total, days))
if days > 0 {
    // The braces insert the two counts. The slash is printed literally.
    println!("{total}/{days} birds per visit")
} else {
    println!("no estimate")
}
```

```sh
airr check --offline --vc=native --vc-report work/biology.airr
airr run --offline work/biology.airr
```

```text
(4, 2)
4/2 birds per visit
```

The ratio is exactly 2 birds per visit. Keeping the two integers also preserves a fractional result when the division is uneven.

## How can we check the rule for an entire notebook?

Try Tuesday's `-1` in the two promises for `birds`. The second promise allows the original count or zero for this record. The first requires a nonnegative result. Together they leave zero as the only choice.

AirR checks those translations for every admitted record. The three-day sum is a worked example. For a larger survey you would also need to bound the totals and decide how to compare visits of unequal duration.

## What if nobody visits?

Replace the arguments `0` and `4` in both sums with `-1`. Run again. The totals are `(0, 0)` and the script prints `no estimate`. An observed mean of zero would require at least one completed visit. Restore the three days.

## Can one comparison double the estimate?

Change only the body of `visits` to `if count <= 0 { 0 } else { 1 }`. Recheck the file. The contract fails at `count = 0`. Dropping Monday would leave four birds over one visit and double the estimate to 4. Restore the strict comparison.
