# Cryptography · Where did the field boundary go?

[Use cases](README.md) · [Core setup](README.md#setup) · [Reading AirR](README.md#reading-airr)

A file catalog uses SHA-256 to turn the bytes of each record into a fixed-length value called a *digest*. One record has the fields `("ab", "c")`. Another has `("a", "bc")`. The program feeds each field to the hash function with a separate `update` call. Will the digests differ?

## What bytes reach SHA-256?

In UTF-8 the letters `a`, `b` and `c` each take one byte. Written in hexadecimal, those bytes are `61 62 63`. Both records send these same bytes in order. A call to `update` adds no separator. We can preserve the split by putting two byte counts in a *header* before the text.

| Fields | Lengths in decimal | Header and payload in hex |
| --- | --- | --- |
| `"ab"`, `"c"` | 2, 1 | `02 01 61 62 63` |
| `"a"`, `"bc"` | 1, 2 | `01 02 61 62 63` |

## Can the reader always recover both lengths?

One byte can hold 256 values, from 0 to 255. Treat the two lengths like two digits in base 256. For `"ab"` and `"c"` the header is `2 * 256 + 1 = 513`. Integer division `513 / 256` recovers 2 and the remainder `513 % 256` recovers 1. The last two `ensures` lines ask AirR to prove this works for every allowed pair.

The script uses AirR's bundled `std::python::hashlib`. No Python installation is needed. `as_bytes().to_vec()` copies the UTF-8 bytes into a vector. To build the header, `as u8` converts each count to one unsigned byte and `c(...)` puts the two bytes in order.

`work/cryptography.airr`

```rust
use std::python::hashlib

fn header(a: i64, b: i64) -> i64
    requires 0 <= a && a < 256
    requires 0 <= b && b < 256
    ensures 0 <= result && result <= 65535
    ensures result / 256 == a
    ensures result % 256 == b
{
    256 * a + b
}

// First try the two ways of splitting the text, with no header.
h := hashlib.sha256()
h.update("ab".as_bytes().to_vec())
h.update("c".as_bytes().to_vec())
g := hashlib.sha256()
g.update("a".as_bytes().to_vec())
g.update("bc".as_bytes().to_vec())
// hexdigest() gives the digest as hexadecimal text.
print(h.hexdigest() == g.hexdigest())

x := header(2, 1)
y := header(1, 2)
print((x, y))
// Start each hash with its two length bytes, then add the same text.
p := hashlib.sha256(c((x / 256) as u8, (x % 256) as u8))
q := hashlib.sha256(c((y / 256) as u8, (y % 256) as u8))
p.update("abc".as_bytes().to_vec())
q.update("abc".as_bytes().to_vec())
print(p.hexdigest() == q.hexdigest())
```

```sh
airr check --offline --vc=native --vc-report work/cryptography.airr
airr run --offline work/cryptography.airr
```

```text
true
(513, 258)
false
```

The first `true` means both ways of splitting the text gave the same digest. The two headers are 513 and 258. Once they are included, the comparison gives `false`.

The two decoder equations also explain uniqueness. If two pairs produced the same header, division by 256 would recover the same first length and taking the remainder would recover the same second length. The range clause keeps the header within 16 bits.

## Why use 256 when the largest count is 255?

Change the body to `255 * a + b`. Run the check again. AirR cannot prove the decoder contract. Now `(1, 0)` and `(0, 255)` both give 255. Restore the multiplier.

The proof covers the arithmetic in `header`. The program supplies the example lengths by hand. A catalog would have to count the actual encoded bytes and check the payload length. The two digest comparisons are observations about these particular inputs. The proof makes no claim about SHA-256 collision resistance.

See [UTF-8 byte offsets](../docs/topics/text.md) for a case where characters and bytes give different counts.
