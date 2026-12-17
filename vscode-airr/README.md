# AirR for VS Code

**A Proof-Directed Systems Programming Language for Heterogeneous Computing**

Write AirR code and see the generated Rust side by side.

## Features

- Syntax highlighting
- Code completion and formatting
- Inferred types and parameter hints
- Go to definition and find references
- Live Rust preview and source navigation
- Optional Lean 4 syntax highlighting

## Getting started

Syntax highlighting works out of the box.

For completion, navigation and Rust previews, [install AirR](https://github.com/airr-lang/airr#quick-start)
with language server support. Put `airr` on your `PATH` or set `airr.server.path`
to the executable's full path in VS Code. Run `airr lsp --help` to check your setup.

Open an `.airr` file in a trusted workspace, press **F1** and choose
**AirR: Preview Rust**.

## Resources

[GitHub](https://github.com/airr-lang/airr) · [Documentation](https://github.com/airr-lang/airr/tree/main/docs) · [VS Code Guide](https://github.com/airr-lang/airr/blob/main/docs/vscode.md)
