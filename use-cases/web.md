# Web development · Can a booking form sell the last seat?

[Use cases](README.md) · [Core setup](README.md#setup) · [Reading AirR](README.md#reading-airr)

The event page for **R&D** offers three seats. A visitor asks for two. The next visitor asks for the last one. A well-meaning edit to the validation rule can leave that seat permanently unavailable, even though the number of seats never goes negative.

## What does a successful request owe the visitor?

Start after the form parser has produced an integer quantity. In `reserve(3, 2)`, `left` is the starting count of three seats, `qty` is the request for two and `result` is the number left afterward.

Read `A implies B` as “when A is true, B must hold.” Two rules cover all requests.

- `qty <= 0 || qty > left` means the request is zero, negative **or** too large. Keep the old count.
- `0 < qty && qty <= left` means the request is positive **and** fits. The remaining seats plus the booked seats must equal the starting count.

The script prints a small piece of HTML that you can read in the terminal. AirR's bundled `std::python::html` module provides `html.escape`, which writes the ampersand in `R&D` as `&amp;` so a browser displays it as text.

`work/web.airr`

```rust
use std::python::html

fn reserve(left: i64, qty: i64) -> i64
    requires left >= 0
    ensures 0 <= result && result <= left
    ensures (qty <= 0 || qty > left) implies result == left
    ensures (0 < qty && qty <= left) implies result + qty == left
{
    // Subtract only after ruling out every invalid quantity.
    if qty <= 0 || qty > left { left } else { left - qty }
}

title := html.escape("R&D")
remaining := reserve(3, 2)
// println! fills each pair of braces with the named value.
println!("<p>{title} — {remaining} left</p>")

// Each test starts with three seats again.
print(reserve(3, 0))
print(reserve(3, -1))
print(reserve(3, 4))
print(reserve(3, 3))
```

```sh
airr check --offline --vc=native --vc-report work/web.airr
airr run --offline work/web.airr
```

```text
<p>R&amp;D — 1 left</p>
3
3
3
0
```

The first line is the page fragment after a request for two seats. A browser displays `R&D — 1 left`. The next four lines correspond to the four requests below.

| Requested | Remaining | Reason |
| --- | --- | --- |
| 0 | 3 | No seats requested |
| -1 | 3 | A negative quantity cannot add a seat |
| 4 | 3 | Too few seats available |
| 3 | 0 | The exact remaining quantity is allowed |

## Is a nonnegative count enough?

Imagine returning `left` on every call. That meets the first promise and correctly handles every rejected request. The last promise, `result + qty == left` on success, forces a real change. It also explains why the subtraction is safe. Only a positive quantity no larger than `left` reaches it.

## Where does the last seat disappear?

In the function body alone, change `qty > left` to `qty >= left`. Recheck. With one seat and a request for one, the edited function returns one. The success promise requires zero. Restore `>`.

## What if two visitors submit together?

Two handlers can both read one seat, both call `reserve(1, 1)` and both get zero. Each call satisfies the contract. A real service needs to coordinate the read and update, for example in a database transaction that detects a competing write.

The proof covers the inventory decision for one call. The [HTML helper](../std/src/python/html.airr) handles the title separately. The printed fragment demonstrates one text value. Form parsing, HTML rendering and concurrent storage each need their own checks.
