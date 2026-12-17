# AirR use cases

Pick a question. Each exercise gives you a file to check, a result to explain and a change that should make a proof fail. You can start on any page.

New to AirR? Start with [making ten](math.md). Write the rule, let a coding agent fill in the function body, then ask AirR to check every starting count. Next, try [the bird survey](biology.md).

| Field | Question | What AirR checks |
| --- | --- | --- |
| [Math education](math.md) | How many more make ten? How much [candy](math.md#share-candy) does each child get? Is 1900 a [leap year](math.md#find-leap-years)? | The missing count, the largest equal share and the rule for century years |
| [Cryptography](cryptography.md) | Why do two different records give the same digest? | Both field lengths survive packing into a header |
| [Economics](economics.md) | Can bread get dearer while a price index stays flat? | The contribution of each price and the largest affordable milk price |
| [Physics](physics.md) | Why does a simulated ball fall too far? | The error after any supported number of steps |
| [Chemistry](chemistry.md) | How can we recognize every balanced version of an equation? | Conservation in both directions and the smallest positive coefficients |
| [Biology](biology.md) | Did the observer see no birds or stay home? | Which records contribute to the total and the visit count |
| [Web development](web.md) | Can a booking form sell the last seat? | Accepted quantities reduce inventory exactly and rejected ones leave it alone |
| [Database development](database.md) | Which rows belong to a duplicate index key? | Two searches partition every sorted input, including empty indexes |

## Setup

Follow the [core setup](../docs/README.md#setup) and create an empty `work/` directory in the checkout. Run commands from the checkout root. Save the AirR listing under the filename shown above it. The examples use the CPU and bundled libraries. The `--offline` flag assumes Cargo dependencies are cached. For a missing package, run once without that flag while online.

## Reading AirR

Start with one call, such as `reserve(3, 2)` on the [booking page](web.md). Three seats are available and a visitor wants two. Follow the call through the function.

| What you see | How to read it |
| --- | --- |
| `fn reserve(left: i64, qty: i64) -> i64` | The function takes two signed 64-bit integers and returns one. Here `left` is 3 and `qty` is 2. |
| `requires left >= 0` | The caller must supply a nonnegative seat count. Three qualifies. |
| `ensures 0 <= result && result <= left` | The function promises a return value between zero and the starting count. Both comparisons must hold. |
| `left - qty` | The last expression in the chosen branch supplies the value. Here it gives 1. |
| `remaining := reserve(3, 2)` | Give that value the name `remaining`. Later, `=` updates a name and `==` tests equality. |

The `requires` and `ensures` lines together form a **contract**. Try a deliberately lazy solution in your head. Returning 3 would satisfy the range above. Which other promise on the booking page forces the answer to be 1?

In the listings, `//` starts a comment. A line such as `use std::python::html` brings a library module into the file. The `::` separators let you follow the path from the standard library, `std`, to the module you want.

## Read the evidence

See the [glossary](../docs/glossary.md) for [verification conditions](../docs/glossary.md#vc) and [Z3](../docs/glossary.md#z3).

- **Run.** `airr run` shows what happens on the printed examples.
- **Check a contract.** `requires` gives the assumptions for a call. `ensures` states what the function owes every caller who meets them. With `--vc=native` an unresolved obligation fails the check. Look for `trusted_z3=0` in the report.
- **Try the edit.** Rerun the check after changing just the indicated expression. A failed check means the checker could not establish the claim. Use the example or the remaining goal to understand why, then restore the file.

For a longer introduction, follow [AirR by Example](../docs/README.md). To save and recheck evidence for a contract, try [proof replay](../docs/topics/replay.md).
