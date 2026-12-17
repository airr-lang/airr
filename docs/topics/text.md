# Which byte starts the date?

After [02 · Median](../by-example/02-median.md) · [Core setup](../README.md#setup).

Count the characters before the year in `Café 2026-12`. What [UTF-8](../glossary.md#utf-8) byte offsets would Rust's `&s[start..end]` need? Then try parsing an order ID one above `i64::MAX`.

`work/text.airr`

```rust
use std::regex
use std::bigint
r := regex.compile("(?P<year>[0-9]+)-(?P<month>[0-9]+)")
for (m in r.find_iter("Café 2026-12")) {
    print((m$start_byte, m$end_byte))
}
print(r.replace("2026-12", "$2/$1"))
a := bigint.parse("9223372036854775808")
print((a * a).to_string())
```

```sh
airr run --offline work/text.airr
airr build --offline work/text.airr -o work/text
./work/text
```

Both runs give

```text
(6, 13)
"12/2026"
"85070591730234615865843651857942052864"
```

The range is half open and counts UTF-8 bytes. The three ASCII letters, the two bytes of `é` and the space take six bytes. The match takes seven. Change `Café` to `Cafe` to move both offsets one byte earlier. The replacement uses the second capture for the month and the first for the year.

Pass the decimal digits as **text** to `bigint.parse` so the value never has to fit in a signed 64-bit literal. The square is exactly 2 to the power 126. Change the final line to `print((a + a).to_string())` and look for `"18446744073709551616"`.
