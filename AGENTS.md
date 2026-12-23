# Writing programs with AirR

First open [examples/tour.airr](examples/tour.airr) and [examples/tour.rs](examples/tour.rs)
side by side. Their line numbers match. Compare the same function in both files
to see how AirR handles bindings, borrowing and errors.

The AirR tour includes proposed syntax and does not compile as a whole.
Use [orders.airr](examples/basics/orders.airr) for a runnable version of the
first lesson. For proofs, compare [the AirR proof tour](examples/proof/tour.airr)
with [its Lean companion](examples/proof/tour.lean).

## Find a public API or example

| Task | Start here |
| --- | --- |
| Start a program | [AirR by Example](docs/README.md), [runnable examples](examples/README.md) and [use cases](use-cases/README.md) |
| Work with values | [Bindings and vectors](docs/by-example/01-scripts.md), [borrowing](docs/by-example/03-borrows.md) and [errors](docs/by-example/04-errors.md) |
| Use a library | [Text](docs/topics/text.md), [JSON](docs/topics/json.md), [tables](docs/topics/data.md) and [web requests](airr_web/README.md) |
| Verify a function | [Contracts](docs/by-example/05-contracts.md), [first proofs](docs/proofs/01-implications.md) and [reusable theorems](docs/topics/airr-math.md) |
| Integrate with other languages | [Call Rust](docs/by-example/10-rust.md), [generate Rust](docs/rust.md#read-the-generated-rust), [TypeScript](docs/typescript.md) and [C++ or C](docs/cpp.md) |
| Inspect code and diagnostics | [Terminal guide](agent-doc.md) and [VS Code](docs/vscode.md) |

## Check your work

Follow the [quick start](README.md#quick-start) and put `airr` on your
`PATH`. From the checkout root, try the first lesson.

```sh
airr check --offline examples/basics/orders.airr
airr run --offline examples/basics/orders.airr
```

Expect `8 units, total 96`.

When implementing a function, keep the user's signature, `requires` and
`ensures` intact. If the contract seems inconsistent, show an input that
exposes the problem.

Run `airr check FILE` on the saved program. For files with `#[test]`
functions, run `airr test FILE` separately. Use `airr run FILE` to confirm
the program's behavior on representative inputs.
