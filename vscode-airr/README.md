# AirR for VS Code

**A Proof-Directed Systems Programming Language for Heterogeneous Computing**

Write AirR code and see the generated code side by side.

## Features

- Syntax highlighting
- Code completion and formatting
- Inferred types and parameter hints
- Go to definition and find references
- Live previews with links back to the AirR source
- Optional Lean 4 syntax highlighting

## Getting started

Syntax highlighting works out of the box.

For completion, navigation and previews, [install AirR](https://github.com/airr-lang/airr#quick-start)
with language server support. Put `airr` on your `PATH` or set `airr.server.path`
to the executable's full path in VS Code. Run `airr lsp --help` to check your setup.

## Preview generated code

Open an `.airr` file in a trusted workspace. Click the preview icon in the editor
title bar or run **AirR: Preview Generated Code** from the Command Palette.
The menu shows which backends your language server supports.

- **AirR: Preview Rust** lets you select and compare Rust lowerings.
- **AirR: Preview TypeScript** opens a script or an exported module. Choose `.ts` or `.d.ts` in the status bar. **Preview options** selects the output mode and runtime (Portable, Browser or Bun). Build the compiler with `--ts` to enable it.
- **AirR: Preview C++** opens `.cpp`. In **Preview options**, choose **Headers** for root exports or choose **Single file**, **Single file with headers** or **Split by module** to preserve public module namespaces. The header views show C++ declarations in `.hpp` and C exports in `.h` when present. You can also select an entry point. Build the compiler with `--cpp` to enable it.

Previews follow unsaved AirR edits, including edits in imported files. They
stay in memory. Use **AirR: Reveal AirR Source** to jump back from a preview,
or **AirR: Copy Build Command** to reproduce it on disk after saving your files.

## Debug AirR through C++

The extension enables breakpoints in saved `.airr` files. Build with
`airr build app.airr --emit=cpp --source-map -o app.cpp`, then compile with
`c++ -std=c++20 -g -O0 app.cpp -o app`. Use LLVM's LLDB DAP extension to
launch the executable. See the [F5 configuration](https://github.com/airr-lang/airr/blob/main/docs/lldb.md#use-f5-in-vs-code).
Omit `--source-map` to step through the generated C++ instead.

## Resources

[GitHub](https://github.com/airr-lang/airr) · [Documentation](https://github.com/airr-lang/airr/tree/main/docs) · [VS Code Guide](https://github.com/airr-lang/airr/blob/main/docs/vscode.md)
