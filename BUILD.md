# Optional tools for ARM64 Linux

Run commands from the checkout root. `./tools/upstream.rs fetch PROFILE`
downloads the selected sources at fixed Git commits into `target/airr-deps`.
`build` also fetches missing checkouts. It rejects modified or mismatched
checkouts. Set `CMAKE_BUILD_PARALLEL_LEVEL` to limit CMake build concurrency.
Upstream builds can download additional dependencies and take hours.

For a complete source build, install Git, C and C++ build tools, CMake, Make,
Ninja, Python 3, Bazelisk, GMP development headers and CUDA Toolkit 13.4.
Use a compatible NVIDIA driver to run CUDA programs.

```sh
./tools/upstream.rs build full
```

This builds LLVM, the full AirR profile, the [XLA](docs/glossary.md#xla) CPU plugin and
[StableHLO](docs/glossary.md#stablehlo) tools, the cuTile writer, [TensorIR](docs/glossary.md#tensorir) and [Lean](docs/glossary.md#lean). Set the runtime
variables below for the tools you use. Each section can also run separately.

## Galactic

Enable the optional `galactic` feature to build the coding agent harness.
Use an ARM64 Linux machine and OpenCode 2.6.6. Everyday use requires no
Python or cloud controller.

```sh
cargo build --locked --release --no-default-features --features galactic --bin airr
export PATH="$PWD/target/release:$PATH"
airr galactic driver opencode
```

In a trusted project, run `airr galactic run "Fix the failing sample" --preview`
to inspect the prompt without making model requests. Omit `--preview`
to start OpenCode with your configured model. Review the draft using
`airr galactic view RUN --json` before applying it with
`airr galactic apply RUN`.

## TypeScript and Bun

TypeScript is opt-in, including for the `full` profile. Use
`./tools/build-airr.rs core --ts` for the CLI or `./tools/build-airr.rs wasm --ts`
for WebAssembly bindings with `preview_ts`. See the [TypeScript guide](docs/typescript.md).

## C++20

Run `./tools/build-airr.rs core --cpp` to add C++ source generation. Use
`--cpp --ts` for both backends. See [C++ and C clients](docs/cpp.md) and
[source debugging with LLDB](docs/lldb.md#debug-airr-through-c).

## LLVM and MLIR

Use `./tools/upstream.rs build mlir` followed by `./tools/build-airr.rs mlir`.
The build script detects the local install. For an existing installation
outside `/usr/lib/llvm-23`, set `MLIR_SYS_230_PREFIX` and `TABLEGEN_230_PREFIX`
to its prefix and `LIBCLANG_PATH` to its library directory.

## XLA and PJRT

StableHLO describes the tensor computation. The [PJRT plugin](docs/glossary.md#pjrt)
connects AirR to the device that will run it.

Run `./tools/build-airr.rs pjrt` and `./tools/upstream.rs build pjrt`.
XLA pins its own StableHLO and LLVM revisions. With an existing installation,
put `stablehlo-opt` and `stablehlo-translate` on PATH and use your plugin path.

```sh
export PATH="$PWD/target/airr-deps:$PATH"
export AIRR_PJRT_CPU_PLUGIN="$PWD/target/airr-deps/pjrt.so"
```

CUDA and TPU PJRT plugins are separate installs. Set `AIRR_PJRT_CUDA_PLUGIN`
or `AIRR_PJRT_TPU_PLUGIN` to an absolute library path for those devices.

## CUDA

Run `./tools/build-airr.rs cuda` and `./target/release/airr gpu doctor --device cuda:0 --smoke`.
[SIMT](docs/glossary.md#simt) uses LLVM 23 tools. For [Tile](docs/glossary.md#tile)
and [TensorIR](docs/glossary.md#tensorir), run `./tools/upstream.rs build cuda`
with lld available. TensorIR downloads its own pinned CUDA Tile and LLVM sources.
CuTe DSL kernels additionally use Python with `nvidia-cutlass-dsl==4.9.0`.

```sh
export AIRR_LLVM_BIN="$PWD/target/airr-deps/llvm/bin"  # for a local LLVM build
export AIRR_TENSOR_IR_BUILD="$PWD/target/airr-deps/tensor-ir/build"
export AIRR_TENSOR_IR_RUNTIME="$PWD/target/airr-deps/tensor-ir.so"
export AIRR_CUTILE_WRITER="$PWD/target/airr-deps/cutile-writer"
```

## Lean

For [Lean imports](docs/topics/lean.md#import-a-theorem-from-lean) and external
proofs, use `elan toolchain install leanprover/lean4:v4.37.0-rc2`. AirR looks
in `ELAN_HOME` (default `~/.elan`). For a Lake project, install the compatible
toolchain named in its `lean-toolchain` file and prepare its dependencies.

To override toolchain selection, run
`./tools/upstream.rs build lean` and set
`AIRR_LEAN_BIN="$PWD/target/airr-deps/lean4/build/release/stage1/bin"`
in the environment. The directory must contain `lean` and `leanexport`.
Project imports also need `lake` in the same directory.
