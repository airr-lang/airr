# TypeScript and Bun

The Rust backend is the default. Enable the optional `ts` Cargo feature to add
TypeScript to the same compiler. Run these commands from the checkout root.

```sh
./tools/build-airr.rs core --ts
export PATH="$PWD/target/release:$PATH"
mkdir -p work
airr build examples/basics/change.airr --emit=ts --source-map -o work/change.ts
```

The last command writes `change.ts` and `change.ts.map`. Source generation
works without Bun. For a debug build with the default CLI tools, use
`cargo build --locked --features ts` and run `target/debug/airr`.

## Run a script

With Bun 1.5 on your path, try the [change example](../examples/basics/change.airr).
Each run prints `14`. The build command produces a standalone executable.

```sh
airr run --backend=bun examples/basics/change.airr
airr build --backend=bun examples/basics/change.airr -o work/change
./work/change
airr repl --backend=bun --no-rc -e 'width := 12.5' -e 'width * 3.5'
```

For the browser, open the [playground](https://airr-lang.github.io/#/play),
choose **TS** and select **JS + proofs** in the file menu. Try this script.
Change `filled` to `6` and select **Check** to see why the call fails.

```airr
fn empty_stars(filled: i64) -> i64
    requires 0 <= filled && filled <= 5
    ensures 0 <= result && filled + result == 5
{ 5 - filled }

filled := 4
empty := empty_stars(filled)
stars := unsafe ts(filled, empty) -> String {
    "★".repeat(Number(filled)) + "☆".repeat(Number(empty))
}
print(stars)
```

AirR verifies the bounds and the total before passing the two counts to
JavaScript. Treat the embedded TypeScript expression as trusted host code.
AirR `i64` values cross the boundary as `bigint`. Here both counts fit exactly
in a JS `number`.

## Export a module

Save the following as `work/area.airr`. The parameters and return value of
type `f64` become TypeScript `number` values.

```airr
pub fn area(width: f64, height: f64) -> f64 {
    width * height
}
```

```sh
airr build work/area.airr --emit=ts-module -o work/area.ts
```

Import `area` from `./area.ts` in a TypeScript app. The compiler also writes
`area.d.ts`. An exported function with `requires` checks its preconditions at
the JS entry point. Keep runtime checks for inputs from outside AirR.

To build a local npm archive, put a `package.json` with `name` and `version`
beside `area.airr` and run `airr build work/area.airr --emit=npm -o work/dist`.
Bun packages the ES module and declarations into a `.tgz` file. Publishing
to a registry is a separate step.

## Choose a target

- `--emit=ts`, `--emit=ts-module` and `--emit=npm` default to a portable JS target.
  Use `--backend=browser` or `--backend=bun` for a runtime-specific build.
- In AirR, select code with `#[cfg(target_backend = "ts")]` or
  `#[cfg(target_runtime = "browser")]`. The compiler's Cargo features and
  the application's configuration are independent.
- Use `std::compat` for shared collections, `std::js` for host objects and
  regular expressions, and the optional [airr_web](../airr_web/README.md)
  package for Web APIs such as URL and Fetch.
- For standalone browser bindings, `./tools/build-airr.rs wasm --ts` adds
  `preview_ts`. The hosted playground already includes both backends and
  opens in Rust mode.
