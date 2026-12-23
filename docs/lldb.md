# Debug AirR, C++ and Rust with LLDB

[Guide](README.md) · [VS Code setup](vscode.md) · [Generated C++](cpp.md) · [Generated Rust](rust.md#read-the-generated-rust)

A customer pays 50 for three items at 12 each. Stop just before the subtraction in [change.airr](../examples/basics/change.airr). Can you see all three inputs? Step over the calculation and look for `change = 14`.

Choose the source file where you want to stop. You can keep the launch configurations together and switch between them in **Run and Debug**.

| Set a breakpoint in | What to run | VS Code configuration |
| --- | --- | --- |
| [AirR through C++](#debug-airr-through-c) | C++ output with `--source-map`, compiled with `-g -O0` | AirR · C++ |
| [Generated C++](#debug-airr-through-c) | Plain C++ output compiled with `-g -O0` | C++ · change |
| [Generated Rust](#debug-the-generated-rust) | An exported Cargo project | Rust · change |
| [Ordinary Rust](#debug-an-existing-rust-project) | Your Cargo binary or the Rust tour | Rust · tour |
| [AirR through Rust](#stop-in-airr-source) | A compiler with `airr dap` and `--lldb` | AirR · current file |

Use [LLDB](https://lldb.llvm.org/use/tutorial.html) for a terminal session. In VS Code, install [LLVM's LLDB DAP extension](https://marketplace.visualstudio.com/items?itemName=llvm-vs-code-extensions.lldb-dap). It starts the debugger for you. With Remote SSH, install the extension and the tools on the workspace host.

These examples use Linux, LLDB 23 and extension 0.4.1. Run commands from the checkout root after [setup](README.md#setup). Check `lldb-23 --version` and `lldb-dap-23 --version`. Adjust the executable paths below if your installation uses different names.

## Debug AirR through C++

Build the CLI with `./tools/build-airr.rs core --cpp`. The C++ compiler turns AirR's `#line` directives into native debug information. LLDB and LLVM's `lldb-dap` read it directly. This works in the public build without the optional AirR adapter.

```sh
target/release/airr build examples/basics/change.airr --emit=cpp --source-map -o target/change.cpp
c++ -std=c++20 -g -O0 target/change.cpp -o target/change
lldb-23 -x target/change
```

In LLDB, enter

```text
breakpoint set --file change.airr --line 5
run
frame variable paid unit_price quantity
next
frame variable change
continue
```

Expect 50, 12 and 3 at line 5, then `change = 14` at line 6. If two modules share a filename, use the absolute path in the breakpoint command. Try the [two-module library](cpp.md#contracts-and-debugging) to inspect a mixed AirR and C++ stack.

The same flag works with `--emit=cpp-single` and `--emit=cpp-split`. Compile every generated source with debug information. The paths in these sources are absolute and local to your build machine. Rebuild after moving the files and omit `--source-map` before distributing generated sources. C++ needs no separate map file. Headers stay unchanged.

AirR keeps local and parameter names when they are valid and unique in the generated function. Reserved names, repeated assignments and compiler temporaries can appear as `v3` or similar. Simple by-value calls can have separate stack frames with names such as `airr_frame_1_0_with_tax`. Specialized or inlined calls may share their caller's frame. Only executable lines can stop, and columns refer to generated C++.

**To debug the generated C++**, repeat the two build commands without `--source-map`. Set the breakpoint in `target/change.cpp` on the subtraction. For VS Code, duplicate **AirR · C++**, name it **C++ · change** and remove `preLaunchTask` so it uses your manually built executable.

## Debug the generated Rust

Start with a fresh export directory. The exported crate includes the dependencies of the generated program.

```sh
airr build --emit=cargo examples/basics/change.airr -o work/change-rs
```

In `work/change-rs/Cargo.toml`, change only `name` under `[[bin]]` to `"change"`. This gives the executable a predictable path. Leave `[package]` unchanged. Build with full debug information so LLDB can read local variables.

```sh
cargo rustc --manifest-path work/change-rs/Cargo.toml -- -C debuginfo=2
lldb-23 -x work/change-rs/target/debug/change
```

Find `let change:` in `work/change-rs/src/main.rs`. The comment above it points to line 5 of `change.airr`. At the `(lldb)` prompt, use the actual Rust line number if it differs from 13.

```text
settings set target.disable-aslr false
breakpoint set --file main.rs --line 13
run
frame variable paid unit_price quantity
next
frame variable change
continue
quit
```

Expect `50`, `12` and `3` before `next`, then `14`. The export is a snapshot. After editing AirR, export to a fresh directory and rebuild.

## Debug an existing Rust project

The [Rust tour](../examples/tour.rs) adds an order to a vector. Build the example and load the Rust toolchain's variable formatters.

```sh
cargo rustc --no-default-features --example tour -- -C debuginfo=2
lldb-23 -x target/debug/examples/tour \
  -o "command script import '$(rustc --print sysroot)/lib/rustlib/etc/lldb_lookup.py'" \
  -o 'settings set target.disable-aslr false'
```

```text
breakpoint set --file tour.rs --line 10
run
frame variable qty
next
frame variable qty
continue
quit
```

The vector grows from `[3, 1, 2]` to `[3, 1, 2, 3]`. For your own binary, use `cargo rustc --bin my_app -- -C debuginfo=2` and open `target/debug/my_app`. Replace `my_app` with your binary target name. This workflow needs only Rust and LLDB.

## Stop in AirR source

This optional Rust workflow requires a build that lists `dap` in `airr --help` and `--lldb` in `airr build --help`. If either is missing, [set AirR breakpoints through C++](#debug-airr-through-c) or [debug the Rust export](#debug-the-generated-rust). The configuration for this workflow uses a compiler built at `target/debug/airr`. Set both the task command and the adapter path to your compiler if it lives elsewhere.

```sh
./target/debug/airr dap --help
./target/debug/airr build examples/basics/change.airr --lldb -o target/airr-lldb-change
```

Keep the executable, `.lldb.rs` and `.lldb.rs.map` together. Rebuild after moving or editing the source. These local debug files can contain machine paths.

If your checkout includes `tools/airr_lldb.py`, load it in LLDB to set AirR breakpoints and inspect the original source at the selected frame.

```sh
lldb-23 -x target/airr-lldb-change \
  -o 'command script import tools/airr_lldb.py' \
  -o 'settings set target.disable-aslr false'
```

```text
airr-break change.airr:5
run
airr-where
frame variable paid unit_price quantity
next
airr-where
frame variable change
continue
quit
```

`airr-where` should show lines 5 and 6. You can shorten `airr-break change.airr:5` to `airr-break 5` when the line matches only one file. Use `bt` to inspect the native Rust call stack.

To debug **the same executable in Rust**, open `target/airr-lldb-change.lldb.rs` and set an ordinary LLDB breakpoint on the `let change:` line. Rebuilding replaces this file.

## Use F5 in VS Code

Open the checkout root as a folder. Merge the entries below into existing files under `.vscode/`. The adapter choice applies to each launch configuration separately. You can keep your existing Rust debugger settings.

### Launch configurations

Save this as `.vscode/launch.json`. The C++ configuration uses LLVM's adapter directly. Build the two Rust examples above before launching them. The last configuration uses the optional AirR adapter.

```json
{
    "version": "0.2.0",
    "configurations": [
        {
            "name": "AirR · C++",
            "type": "lldb-dap",
            "request": "launch",
            "debugAdapterExecutable": "/usr/bin/lldb-dap-23",
            "preLaunchTask": "Compile AirR C++ for LLDB",
            "program": "${workspaceFolder}/target/change",
            "cwd": "${workspaceFolder}",
            "disableASLR": false
        },
        {
            "name": "Rust · change",
            "type": "lldb-dap",
            "request": "launch",
            "debugAdapterExecutable": "/usr/bin/lldb-dap-23",
            "debugAdapterArgs": [],
            "program": "${workspaceFolder}/work/change-rs/target/debug/change",
            "cwd": "${workspaceFolder}",
            "sourcePath": "${workspaceFolder}/work/change-rs",
            "disableASLR": false
        },
        {
            "name": "Rust · tour",
            "type": "lldb-dap",
            "request": "launch",
            "debugAdapterExecutable": "/usr/bin/lldb-dap-23",
            "debugAdapterArgs": [],
            "program": "${workspaceFolder}/target/debug/examples/tour",
            "cwd": "${workspaceFolder}",
            "sourcePath": "${workspaceFolder}",
            "disableASLR": false
        },
        {
            "name": "AirR · current file",
            "type": "lldb-dap",
            "request": "launch",
            "debugAdapterExecutable": "${workspaceFolder}/target/debug/airr",
            "debugAdapterArgs": ["dap", "--lldb-dap", "/usr/bin/lldb-dap-23"],
            "preLaunchTask": "Build current AirR file for LLDB",
            "program": "${workspaceFolder}/target/airr-lldb-${fileBasenameNoExtension}",
            "cwd": "${workspaceFolder}",
            "args": []
        }
    ]
}
```

For the Rust file saved by `--lldb`, duplicate **Rust · change**, give it a new name, set `program` to `${workspaceFolder}/target/airr-lldb-change` and remove `sourcePath`. Open the adjacent `.lldb.rs` file to set breakpoints. For an ordinary Cargo binary, adapt **Rust · tour** by changing `program` to your executable.

### Build tasks

Save this as `.vscode/tasks.json`. **AirR · C++** generates and compiles the change example in sequence. To debug a different script, change the input path in the first task. **AirR · current file** uses the last task and starts `airr dap` through `debugAdapterArgs`.

```json
{
    "version": "2.0.0",
    "tasks": [
        {
            "label": "Generate AirR C++ for LLDB",
            "type": "process",
            "command": "${workspaceFolder}/target/release/airr",
            "args": [
                "build", "examples/basics/change.airr", "--emit=cpp",
                "--source-map", "-o", "target/change.cpp"
            ],
            "options": { "cwd": "${workspaceFolder}" },
            "problemMatcher": []
        },
        {
            "label": "Compile AirR C++ for LLDB",
            "type": "process",
            "dependsOn": "Generate AirR C++ for LLDB",
            "command": "c++",
            "args": ["-std=c++20", "-g", "-O0", "target/change.cpp", "-o", "target/change"],
            "options": { "cwd": "${workspaceFolder}" },
            "problemMatcher": "$gcc"
        },
        {
            "label": "Build current AirR file for LLDB",
            "type": "process",
            "command": "${workspaceFolder}/target/debug/airr",
            "args": [
                "build", "${file}", "--lldb",
                "-o", "${workspaceFolder}/target/airr-lldb-${fileBasenameNoExtension}"
            ],
            "options": { "cwd": "${workspaceFolder}" },
            "problemMatcher": []
        }
    ]
}
```

The AirR extension enables breakpoints in `.airr` files. If you have an older version, you can enable them for this workspace in `.vscode/settings.json`.

```json
{
    "debug.allowBreakpointsEverywhere": true
}
```

### Stop, inspect and step

1. Open a source file. Press **F9** on `let change:` in the exported Rust, `add_order(&mut qty, 3)` in the Rust tour, or line 5 of `change.airr`.
2. Open **Run and Debug** with **Ctrl+Shift+D**, select the matching configuration and press **F5**. The AirR task builds the active file, so keep the entry file active when you start.
3. At the breakpoint, hover over a variable or expand **Variables**. Press **F10** to execute the current line. Check `change = 14` in either change example. In the Rust tour, try **F11** to enter `add_order` and **Shift+F11** to return.
4. Press **F5** to continue or **Shift+F5** to end the session.

| Symptom | What to try |
| --- | --- |
| Hollow breakpoint | Choose the profile for the open file. Rebuild and pick a line with executable code. |
| A line stops more than once | One statement can have several machine code locations. Toggle its breakpoint off with F9 and step again. |
| Missing locals or names like `_value5` | Use a debug build with full variable information. The checked AirR backend can introduce temporary names. |
| A vector shows implementation fields | `airr dap` loads Rust formatters automatically. For plain [LLDB DAP](https://lldb.llvm.org/use/lldbdap.html), run `rustc --print sysroot` and replace `/toolchain` in the launch property `"initCommands": ["command script import '/toolchain/lib/rustlib/etc/lldb_lookup.py'"]` with the printed path. Restart the session. |
