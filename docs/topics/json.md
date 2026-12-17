# Is a missing key the same as JSON null?

After [02 · Median](../by-example/02-median.md) · [Core setup](../README.md#setup). The modules below ship with AirR. You need no Python installation.

Compare two ways of representing [missing information](../glossary.md#missing-values). Give the note a JSON `null` value and leave the key `missing` out altogether.

`work/order.json`

```json
{"shop":"Café","qty":2,"note":null}
```

`work/json.airr`

```rust
use std::python::prelude::*
order := json.loads(Path("work/order.json").read_text()?)?
print(order.get("missing"))
print(order.get("note"))
println!("{}", json.dumps(order, indent = 2, sort_keys = true, ensure_ascii = false)?)
```

```sh
airr run --offline work/json.airr
airr build --offline work/json.airr -o work/show
./work/show
```

Both programs print

```text
None
Some(Value(text = "null"))
{
  "note": null,
  "qty": 2,
  "shop": "Café"
}
```

`get` returns an option. A present key carries a JSON value, even when its text is `null`. The first `?` propagates a file read error and the second a parse error. Neither error becomes a missing key. The named arguments sort keys, indent by two spaces and preserve the accented letter. Try `ensure_ascii = true` and compare the serialized shop name.

## Inspect one value

```sh
airr repl --no-rc -e 'use std::python::prelude::*' \
  -e 'order := json.loads(Path("work/order.json").read_text()?)?' \
  -e 'order.get("note")'
```

The REPL shows `Some` with the text `"null"`. Remove the `note` key from the file and run the same command to get `None`. Restore the input.

## Read a pipe

In a copy called `work/pipe.airr`, change only `Path("work/order.json").read_text()?` to `sys.stdin().read()?`. Run it as a script so standard input is available for the data.

```sh
airr run --offline work/pipe.airr < work/order.json
printf '{\n]' | airr run --offline work/pipe.airr
```

The first command reproduces the order. The second should fail with `ResultError`. The AirR location points at the call that propagated the error. The parser's `line 2 column 1` points at `]` in the input, where an object key or a closing brace was expected.

See the [Python-style modules](../../std/src/python/mod.airr) and [JSON implementation](../../std/src/python/json.airr).
