# AirR - A Proof-Directed Systems Programming Language for Heterogeneous Computing

**Humans specify. Agents implement. AirR verifies. Rust speed without rewrite.**

Visit [airr-lang.github.io](https://airr-lang.github.io) to use AirR in your browser.

> **AirR is under active development.** Its APIs may change frequently.

AirR generates Rust from your checked program, so you can build a native executable without rewriting the code by hand.

```mermaid
flowchart LR
    H["Human<br/>Define the contract"] --> A["Agent<br/>Write the function body"]
    A --> V["AirR<br/>Check the contract"]
    V -->|Unproved goal| A
    V -->|Verified| R["Rust compiler<br/>Build native code"]
    style H fill:#eff6ff,stroke:#2563eb,color:#1e3a8a
    style A fill:#f5f3ff,stroke:#7c3aed,color:#4c1d95
    style V fill:#ecfdf5,stroke:#059669,color:#064e3b
    style R fill:#fff7ed,stroke:#ea580c,color:#7c2d12
```

The CPU-only `core` build has been
tested on Linux (arm64 and x86_64), macOS (Apple silicon and Intel) and
Windows 11 (x86_64 MSVC).

## [Use cases](use-cases/README.md)

Pick a question, check the proof, then change one line to see why it fails.

| Field | Question |
| --- | --- |
| Math education | [How many more make ten?](use-cases/math.md) · [Share candy](use-cases/math.md#share-candy) · [Find leap years](use-cases/math.md#find-leap-years) |
| Cryptography | [Why do two different records give the same digest?](use-cases/cryptography.md) |
| Economics | [Can bread cost more while a price index stays flat?](use-cases/economics.md) |
| Physics | [Why does a simulated ball fall too far?](use-cases/physics.md) |
| Chemistry | [Which coefficients balance the equation for water?](use-cases/chemistry.md) |
| Biology | [Did the observer see no birds or stay home?](use-cases/biology.md) |
| Web development | [Can a booking form sell the last seat?](use-cases/web.md) |
| Database development | [How can an index find every row with the same key?](use-cases/database.md) |

## Guides and tools

**[Develop in VS Code](docs/vscode.md)** · **[Glossary](docs/glossary.md)** · [Quick start](#quick-start)

Follow a name to its definition, edit AirR beside [live Rust output](docs/vscode.md#preview-rust-side-by-side)
and compare the editor buffer with the saved program. See the [extension overview](vscode-airr/README.md)
or [configure the editor](docs/vscode.md#editor-settings).

**[AirR by Example](docs/README.md)** takes four orders from a script to a
verified sort and binary search. Try [breaking a stable sort](docs/by-example/06-sort.md)
or start with the [Rust quick reference](docs/rust.md).
The [examples directory](examples/README.md) contains ready-to-run scripts,
mixed projects and optional backend examples.
On Linux, [find a second way to make 1729](docs/topics/proof-search.md)
with a CPU or CUDA worker and replay the proof on the CPU.
Try [optimization proofs](proof-optimization/README.md) to find linear
weights, prove a sum-of-squares bound or maximize a function on a disk.
[Choose an open-source solver](proof-optimization/README.md#choose-an-open-source-solver)
using timings for seven kinds of problems.
The [agent guide](agent-doc.md) walks through an edit using `airr query`,
machine-readable diagnostics and a focused test.

## Quick start

Install rustup and a system C compiler/linker. On Ubuntu, install
`build-essential`. On macOS, run `xcode-select --install` if the
Command Line Tools are missing. On Windows, install Visual Studio Build
Tools with the Desktop development with C++ workload and the Windows SDK.
Use the x86_64 MSVC Rust toolchain.

From this checkout, rustup installs the pinned Rust nightly and rust-docs-json.
Cargo uses Cargo.lock to fetch the Rust dependencies.

On Intel Macs, run `rustup component add rust-src` from this checkout before
using `std::rust`. When the bundled API index targets Apple silicon, AirR uses
the matching Rust sources to build and cache an Intel index locally.

On Linux or macOS, run

```sh
./tools/build-airr.rs core
./target/release/airr -c 'print(6 * 7)'
```

On Windows, run in PowerShell

```powershell
cargo -Zscript tools/build-airr.rs core
.\target\release\airr.exe -c "print(6 * 7)"
```

Expect `42`. Keep the toolchain for compiling and running source files.
The first `airr repl` session can fetch additional Rust dependencies.

To use `airr` from other directories, add the absolute path to
`target/release` to your `PATH`. Keep the checkout when using native
compiler plugins.

### Choose CLI queries and editor support

The build script includes `query` for terminal queries and `lsp` for the
[language server](docs/glossary.md#lsp) by default for every profile.
Use `--no-lsp` to keep queries without the language server, or `--no-query`
to omit CLI queries. Both flags together leave the local compiler service,
JSON diagnostics and Rust generation available.

With Cargo, choose the features explicitly.

```sh
cargo build --locked --release --no-default-features --features core --bin airr
cargo build --locked --release --no-default-features --features core,query --bin airr
cargo build --locked --release --no-default-features --features core,lsp --bin airr
```

### Enable TypeScript

The default compiler targets Rust. To add [TypeScript and Bun](docs/typescript.md)
to the same CLI, run `./tools/build-airr.rs core --ts` or `cargo build --locked --features ts`.
Generating TypeScript works without Bun. Use Bun to run scripts or build a standalone executable.

### Enable C++

Run `./tools/build-airr.rs core --cpp` to enable [C++ generation](docs/cpp.md), or add `--ts`
for both backends. Try a script with a C++20 compiler.

```sh
target/release/airr build examples/basics/change.airr --emit=cpp -o target/change.cpp
c++ -std=c++20 target/change.cpp -o target/change
target/change
```

Expect `14`. For local builds, we recommend [Safe C++](https://github.com/safe-c-project/safe-c)
for its additional checks. GCC and Clang also work.

For [AirR breakpoints in LLDB or VS Code](docs/lldb.md#debug-airr-through-c),
add `--source-map` to the AirR command and `-g -O0` to the C++ command.
Use `--emit=cpp` to export the library root. For a
crate with public submodules, these options preserve C++ namespaces.

| Build options | Output with `-o out/shop.cpp` |
| --- | --- |
| `--emit=cpp-single` | One self-contained `shop.cpp` |
| `--emit=cpp-single --cpp-headers` | One self-contained `shop.cpp` plus public headers |
| `--emit=cpp-split` | `shop.cpp`, module sources such as `shop.orders.cpp`, and shared public headers |

Compile each generated source once. Clients include `shop.hpp` for ordinary
public functions and `shop.h` for `pub extern "C" fn` exports. AirR omits
empty headers. C exports keep global C linkage. Use `--entry orders::amount`
to select one function or [preview the output in VS Code](docs/vscode.md).

Exported functions check `requires` before running their bodies. A failed
check throws `std::runtime_error` with `ContractError` in C++ or returns 1
through the C ABI. AirR verifies `ensures` at compile time. Guards involving
integer arithmetic or vector lengths use the compiler's `__int128_t` type.

## Optional builds on ARM64 Linux

Run `./tools/build-airr.rs PROFILE` from the repository root. Each build
replaces `target/release/airr`. Plain `cargo build --locked` builds debug core with queries and LSP.

| Profile | Adds to core | External tools |
| --- | --- | --- |
| `pjrt` | [XLA](docs/glossary.md#xla) tensor execution | [StableHLO](docs/glossary.md#stablehlo) tools and a [PJRT](docs/glossary.md#pjrt) plugin at runtime |
| `cuda` | CUDA tensors and GPU commands | NVIDIA driver, CUDA toolkit and kernel-specific tools at runtime |
| `mlir` | CPU JIT and debug source maps | LLVM/MLIR 23 development files and libclang at build time |
| `full` | All three options | Combined requirements above |

Lean is optional for every profile. Local proof checking uses the bundled
proof kernel. See [optional tool setup](BUILD.md) to fetch pinned upstream
sources or use an existing installation. See [NOTICE](NOTICE) for licensing.

[The link to the PDF paper](https://oscholar.cn/paper/3309946) - AirR: A Proof-Directed Systems Programming Language for Heterogeneous Computing
