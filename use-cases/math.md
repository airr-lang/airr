# Math education · From making ten to leap years

[Use cases](README.md) · [Core setup](README.md#setup) · [Reading AirR](README.md#reading-airr)

## How many more make ten?

Seven of these ten circles are filled. How many are empty?

```
● ● ● ● ●
● ● ○ ○ ○
```

Subtract to find the answer (`10 - 7 = 3`). Add to check it (`7 + 3 = 10`).

### You write the rule

You can give a coding agent just these three lines. The first names the function and says it takes an integer (`i64`) and returns one. The next two lines are its **contract**.

```airr
fn missing(filled: i64) -> i64
    requires 0 <= filled && filled <= 10
    ensures filled + result == 10
```

- `requires` says how many circles may already be filled. The count must be at least 0 **and** at most 10. AirR writes “and” as `&&`.
- `ensures` says how to check the answer (`result`). The filled circles plus the empty ones must add up to ten. Read `==` as “equals.”

### An agent can write the calculation

The **function body** is the code between braces. Try sending the three lines above with this request.

> Write the body of `missing`. Keep my three lines unchanged. Save the completed function in `work/math.airr`, add `print(missing(7))` below it, and run `airr check --offline --vc=native --vc-report work/math.airr`.

Here is one solution. You can also save it yourself as `work/math.airr`.

```rust
fn missing(filled: i64) -> i64
    requires 0 <= filled && filled <= 10
    ensures filled + result == 10
{
    // For the picture above, this gives 10 - 7.
    10 - filled
}

print(missing(7))
```

### AirR checks the rule

The first command checks the contract for all eleven starting counts, from 0 through 10. The second runs the example.

```sh
airr check --offline --vc=native --vc-report work/math.airr
airr run --offline work/math.airr
```

After the check report, you should see the number of empty circles.

```text
3
```

### What if we always answer three?

Replace `10 - filled` with `3`. That still gives the right answer for seven filled circles. Run the first command again.

AirR reports `cannot prove ensures`. Look for `counterexample`, a case where the answer fails. With `filled=0`, coloring in three circles leaves seven empty.

Restore `10 - filled`. Now try `print(missing(10))`. What should you see if every circle is already filled?

## Share candy

Five children share 17 candies. Give each child three and you have two left. Could you give everyone one more?

You can describe a fair share without telling the agent to divide. The number left over is `total - kids * result`. Two rules pin down the answer.

- You have enough candy for everyone to get their share. The leftover count is at least zero.
- You cannot give everyone one more. Fewer than `kids` candies remain.

Give the agent just the lines above the opening brace. In this solution, `/` divides whole numbers and drops the fractional part. The line `each := share(17, 5)` names the answer `each`.

`work/candy.airr`

```rust
fn share(total: i64, kids: i64) -> i64
    requires total >= 0 && kids > 0
    ensures 0 <= total - kids * result && total - kids * result < kids
{
    total / kids
}

each := share(17, 5)
print(each)            // Candies per child.
print(17 - 5 * each)   // Candies left in the bag.
```

```sh
airr check --offline --vc=native --vc-report work/candy.airr
airr run --offline work/candy.airr
```

```text
3
2
```

**Try a mix-up.** The operator `%` gives the remainder. Replace `total / kids` with `total % kids` and rerun the check. For 17 candies this would give each child two and leave seven in the bag. That's enough for another round. Which rule caught the mistake? Restore `total / kids`.

## Find leap years

Both 1900 and 2000 divide evenly by four. Only one had a February 29. Which one?

Use the Gregorian calendar for the years 1900 through 2100. For a year ending in 00, check whether 400 divides it evenly. For any other year, check whether 4 divides it evenly.

The answer is a `bool`, either `true` or `false`. Read the contract one line at a time.

- `year % 400 == 0` means dividing by 400 leaves no remainder. The symbol `!=` means “does not equal.”
- `A implies B` means “whenever A holds, B must hold.” In the second promise, `!result` means the answer must be false.
- In the body, `if` picks the test for century years and `else` handles all other years.

`work/leap.airr`

```rust
fn is_leap(year: i64) -> bool
    requires 1900 <= year && year <= 2100
    ensures year % 400 == 0 implies result
    ensures (year % 100 == 0 && year % 400 != 0) implies !result
    ensures year % 100 != 0 implies (result == (year % 4 == 0))
{
    // Century years have their own test.
    if year % 100 == 0 { year % 400 == 0 } else { year % 4 == 0 }
}

print(is_leap(1900))
print(is_leap(2000))
print(is_leap(2024))
print(is_leap(2025))
```

```sh
airr check --offline --vc=native --vc-report work/leap.airr
airr run --offline work/leap.airr
```

```text
false
true
true
false
```

**Try the four-year shortcut.** Replace the entire `if` line with `year % 4 == 0` and check again. The shortcut gets 2000, 2024 and 2025 right. AirR finds the exception at 1900. Restore the original line and predict the answer for 2100.
