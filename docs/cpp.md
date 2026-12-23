# Generate C++ and call AirR from C

[Guide](README.md) · [VS Code preview](vscode.md#preview-typescript-or-c) · [Debug with LLDB](lldb.md#debug-airr-through-c)

AirR checks your program and generates C++20 source. For local builds, we recommend [Safe C++](https://github.com/safe-c-project/safe-c) for its additional checks. You can also use GCC or Clang with C++20 support.

In the [AirR playground](https://airr-lang.github.io/#/play), select **C++** to preview the generated code. **Check** and **Run** use CPPBolt in your browser. CPPBolt supports a subset of C++17. If a feature is unavailable, download `main.cpp` from the preview and compile it locally.

## Run a script

Run these commands from the checkout root.

```sh
./tools/build-airr.rs core --cpp
export PATH="$PWD/target/release:$PATH"
mkdir -p work
airr build examples/basics/change.airr --emit=cpp -o work/change.cpp
c++ -std=c++20 work/change.cpp -o work/change
work/change
```

Expect `14`. The generated program uses the C++ standard library. You can also build the compiler with `cargo build --locked --release --no-default-features --features cpp --bin airr`. Add `--ts` to the build script if you want both source backends.

## Export a library

An item priced at 8 costs 9 after a 12.5% tax. Save the following three files under `work/shop/`. Create the directories with `mkdir -p work/shop/src`.

**`work/shop/AirR.toml`**

```toml
[package]
name = "shop"
version = "0.1.0"
```

**`work/shop/src/lib.airr`**

```airr
pub mod orders

pub fn total(price: f64) -> f64 {
    orders::with_tax(price)
}

pub extern "C" fn shop_total(price: f64) -> f64 {
    total(price)
}
```

**`work/shop/src/orders.airr`**

```airr
pub fn with_tax(price: f64) -> f64 {
    tax := price * 0.125
    price + tax
}
```

Generate a source file per public module and two headers.

```sh
airr build work/shop --emit=cpp-split -o work/shop.cpp
```

| Output | Contents |
| --- | --- |
| `shop.cpp` | Root definitions |
| `shop.orders.cpp` | Definitions in `shop::orders` |
| `shop.hpp` | C++ declarations for `shop::total` and `shop::orders::with_tax` |
| `shop.h` | C declaration for the global symbol `shop_total` |

### C++ client

Save this as `work/client.cpp`.

```cpp
#include "shop.hpp"
#include <iostream>

int main() {
    std::cout << shop::total(8.0) << '\n';
}
```

```sh
c++ -std=c++20 work/shop.cpp work/shop.orders.cpp work/client.cpp -o work/client
work/client
```

Expect `9`. Try calling `shop::orders::with_tax(8.0)` directly. Ordinary `pub fn` exports use the C++ ABI. Build the client and the library with compatible C++ toolchains.

### C client

Save this as `work/client.c`.

```c
#include "shop.h"
#include <stdio.h>

int main(void) {
    double result = 0;
    int status = shop_total(8.0, &result);
    if (status != 0) return 1;
    printf("%.0f\n", result);
    return 0;
}
```

```sh
cc -std=c11 -c work/client.c -o work/client.o
c++ -std=c++20 work/shop.cpp work/shop.orders.cpp work/client.o -o work/c-client
work/c-client
```

Expect `9`. Only `pub extern "C" fn` declarations go in the C header. Compile the caller as C and link with the C++ driver. A C export returns a status and writes the result through its last argument only on success. Check for zero before reading it. Invalid arguments and evaluation failures return a nonzero status.

## Choose a layout

Use the same input directory with one of these options. AirR omits empty headers.

| Options | Output for this library |
| --- | --- |
| `--emit=cpp` | Root exports only, `total` and `shop_total`, with headers |
| `--emit=cpp-single` | One self-contained source including the public module tree |
| `--emit=cpp-single --cpp-headers` | The single source plus `.hpp` and `.h` |
| `--emit=cpp-split` | A source per exported module and shared headers |

The last three forms preserve the crate and module namespaces for C++. Use `--entry orders::with_tax` to select one public function. In split builds you can compile the sources in parallel and reuse unchanged object files. Compile each source once. Keep your edited files separate from the generated files.

## Contracts and debugging

AirR verifies `ensures` when you build. Exported functions check `requires` at entry. A failed precondition throws `std::runtime_error` containing `ContractError` in C++ and returns status 1 through the C interface. Guards involving wide integer arithmetic or vector lengths need `__int128_t`, which MSVC does not provide.

To follow a call through the two AirR files, rebuild the split example with source locations.

```sh
airr build work/shop --emit=cpp-split --source-map -o work/shop.cpp
c++ -std=c++20 -g -O0 work/shop.cpp work/shop.orders.cpp work/client.cpp -o work/client
lldb-23 -x work/client
```

At the LLDB prompt, enter

```text
breakpoint set --file orders.airr --line 2
run
bt
next
frame variable price tax
continue
```

Look for `orders.airr`, `lib.airr` and `client.cpp` in the stack. After the step, `price` is 8 and `tax` is 1. Several entry points can share the same AirR line, so one breakpoint may have several locations. See [LLDB and VS Code](lldb.md#debug-airr-through-c) for script debugging, local paths and the F5 configuration.
