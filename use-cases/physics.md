# Physics · Why does a falling object travel too far in a simulation?

[Use cases](README.md) · [Core setup](README.md#setup) · [Reading AirR](README.md#reading-airr)

Drop a ball from rest. Take downward as positive and use constant acceleration of 10 m/s². After one second the ball should have fallen 5 metres. A simulation updates the speed first, then uses that speed for the entire step. With two steps it reports 7.5 metres. Where did the extra 2.5 metres come from?

## Which speed represents a step?

In the first half-second the speed rises from 0 to 5 m/s. With constant acceleration the mean speed is halfway between them, 2.5 m/s. That gives a distance of 1.25 m. Using the end speed for the whole half-second gives 2.5 m.

To keep the proof in integers, let `h` be the step length in seconds. Count speed in units of `h` m/s and distance in units of `h²` metres. For a half-second step, one speed unit is 0.5 m/s and one distance unit is 0.25 m. The two distances above become 5 and 10 units. In these units every step starts at some speed `v`, ends at `v + 10` and has mean speed `v + 5`.

## What should stay true as we add steps?

`right` adds the distances obtained using the speed at the right end of each time interval. `mid` uses the mean speed. After `i` steps we expect a gap of `5 * i`.

A loop **invariant** is a fact AirR checks before the first step and after each complete trip through the loop. The `decreases n - i` line explains why the loop stops. The number of steps left starts at `n`, falls by one each time and cannot go below zero.

`work/physics.airr`

```rust
fn midpoint(v: i64) -> i64
    requires 0 <= v && v <= 10000
    ensures 2 * result == v + (v + 10)
    ensures v < result && result < v + 10
{
    v + 5
}

fn excess(n: i64) -> i64
    requires 0 <= n && n <= 1000
    ensures result == 5 * n
{
    // := introduces a name. The loop uses = to update it.
    i := 0
    right := 0
    mid := 0
    while i < n
        invariant 0 <= i && i <= n
        // Even step 1,000 adds only 9,995 units to mid.
        invariant 0 <= mid && mid <= 10000 * i
        invariant right == mid + 5 * i
        decreases n - i
    {
        v := 10 * i  // Speed after i completed steps.
        right = right + (v + 10)
        mid = mid + (v + 5)
        i = i + 1
    }
    right - mid
}

// Both runs last one second. Each uses its own distance unit.
two := midpoint(0) + midpoint(10)
four := two + midpoint(20) + midpoint(30)
print((two, two + excess(2)))
print((four, four + excess(4)))
```

```sh
airr check --offline --vc=native --vc-report work/physics.airr
airr run --offline work/physics.airr
```

```text
(20, 30)
(80, 100)
```

Each pair contains the midpoint distance and the distance obtained by always using the end speed. Convert each row with its own step size.

| Steps in one second | Step `h` | Distance unit | Midpoint | End speed | Excess |
| --- | --- | --- | --- | --- | --- |
| 2 | 1/2 s | 1/4 m | 20/4 = 5 m | 30/4 = 7.5 m | 2.5 m |
| 4 | 1/4 s | 1/16 m | 80/16 = 5 m | 100/16 = 6.25 m | 1.25 m |

## Why does halving the step halve the error?

Both sums start at zero. Each step adds `v + 10` to one sum and `v + 5` to the other. The difference grows by exactly 5 regardless of the starting speed. When `i` reaches `n`, the invariant gives `right - mid == 5 * n`.

For every allowed `n` the loop proves an excess of `5 * n` distance units. To cover one second with `n > 0`, set `h = 1/n`. Converting back gives `5 * n * h² = 5/n` metres. Doubling the step count halves this excess.

## What breaks the invariant?

Change `right + (v + 10)` to `right + (v + 9)`. AirR reports `cannot prove invariant preservation`. After the first step the gap is 4 and the invariant demands 5. Restore the update.

The calculation assumes constant acceleration throughout each step. Drag would change the speed curve and the midpoint argument. The integer proof also leaves floating-point rounding outside the model.
