# Try an expression, a notebook or a C caller

Start with [core setup](README.md#setup). These are independent ways to use the compiler.

## Read code and check changes

For a terminal workflow, use the [agent guide](../agent-doc.md) to trace a
call to its definition, list references and verify a change.

For an [editor workflow](vscode.md), inspect inferred types, jump to a
definition and preview Rust beside an unsaved file. Run `airr lsp --help`
to check for [language server support](glossary.md#lsp).
Use the terminal to check a file. For a machine-readable result, run

```sh
airr check --offline --diagnostics=jsonl examples/basics/change.airr
```

A clean check exits with status 0 and prints nothing. A failed check exits with
status 1 and prints one JSON object for the first error. Version 1 uses one-based
lines and Unicode character columns. When available, `byte_start` and `byte_end`
are zero-based UTF-8 offsets with an exclusive end. Review each spelling
suggestion, verify the original bytes still match `old`, then rerun the check
after editing. Multiple suggestions are alternatives.

## Format AirR files

```sh
airr fmt --stdout src/main.airr
airr fmt src
airr fmt --check src
printf 'x:=c(1,2)\n' | airr fmt -
```

`airr fmt` rewrites files in place with four-space indentation. With no paths,
it searches the current directory. Directory searches include `.airr` files
and skip ignored files, hidden directories, `target` and `node_modules`.
Use `--stdout` to preview one file. Use `-` to read stdin and write stdout.
`--check` lists files that need formatting and exits with status 1 without
writing. A parse error prevents writes to the whole batch. The formatter
does not load project plugins or reformat embedded Rust.

## Repeat a check on Linux

Start a local compiler service to reuse parsed standard library modules across
CLI invocations and new editor sessions. Edit a file between checks to try it.

```sh
airr server start
airr check --offline --diagnostics=jsonl examples/basics/change.airr
mkdir -p work
airr build examples/basics/change.airr --emit=rust -o work/change.airr.rs
airr server status --json
airr server stop
```

By default, supported commands connect to a running service. Pass
`--server=auto` to start one on demand or `--server=off` to run locally.
The service exits after 15 idle minutes without clients. Use
`airr server start --cache-size-mb 256` for a fixed cache budget.
Checks still validate the current program. Failed checks and requests needing
external tools use the local compiler. The CLI writes the generated Rust file.

## Keep a value in the REPL

```sh
airr -c 'print(6 * 7)'
airr repl --no-rc -e 'x := 6' -e 'x * 7'
```

Both print `42`. The second keeps the binding from the first expression. Run `airr repl --no-rc` for an interactive session without startup files. Enter `x := 6` and then `x * 7` on separate lines. The first session can fetch additional Rust crates. To inspect an existing script, try `airr -i work/sales.airr` after [chapter 01](by-example/01-scripts.md).

## Use a notebook

This optional client needs Python with `ipykernel` and `jupyter_client` plus a notebook front end. In a Python environment with JupyterLab installed and `airr` on your path, run

```sh
python3 repl-jupyter/kernel.py install --language airr --no-rc
jupyter lab
```

Choose **AirR REPL** for a new notebook. Enter `x := 6` in the first cell and `x * 7` in the second. Run both in order to see `42`. Restarting the kernel clears the binding. The [installer](../repl-jupyter/kernel.py) records the executable path. Run it again if you move the checkout.

## Call a scalar function from C

Use Linux with a C compiler for the commands in this section. Start with an ordinary command-line entry so you can test the arithmetic separately from linking.

`work/add.airr`

```rust
pub fn add(a: i64, b: i64)! -> i64 { a + b }
```

```sh
airr build --offline --entry add work/add.airr -o work/add
./work/add 20 22
```

Expect `42`. Passing `9223372036854775807 1` instead should report `OverflowError`. The shared library interface separates a status code from an output slot. Use the result only when the status is zero.

`work/client.c`

```c
#include <stdint.h>
#include <stdio.h>

extern int add(int64_t a, int64_t b, int64_t *out);

int main(void) {
    int64_t out;
    int status = add(20, 22, &out);
    if (status != 0) return 1;
    printf("%lld\n", (long long)out);
    return 0;
}
```

```sh
airr build --offline --emit=cdylib --entry add work/add.airr -o work/libadd.so
cc work/client.c -Lwork -ladd -Wl,-rpath,'$ORIGIN' -o work/client
./work/client
```

The client also prints `42`. The quoted `$ORIGIN` lets the Linux loader find the shared library beside the executable. Keep the output pointer valid and writable for the duration of the call. The declaration above is specific to this scalar signature.

For source-level inspection, follow [the generated Rust](rust.md#read-the-generated-rust). To share strings and async code with an existing Rust crate, see [chapter 10](by-example/10-rust.md).
