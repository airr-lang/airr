# Edit AirR beside the code it generates

[Guide](README.md) · [Glossary](glossary.md) · [Extension overview](../vscode-airr/README.md) · [Settings](#editor-settings) · [Debug with LLDB](lldb.md#use-f5-in-vs-code)

A buyer pays 50 for three items at 12 each. Change the quantity to four. Can you see the new value in Rust while the terminal still prints the old change of 14?

## Connect the editor

The extension uses the [Language Server Protocol (LSP)](glossary.md#lsp) to ask the AirR compiler about open files. The extension starts the server for you.

1. Follow [core setup](README.md#setup) and run `airr lsp --help` from the checkout root. Look for `Usage: airr lsp [--stdio]`. The [build script](../README.md#choose-cli-queries-and-editor-support) includes editor support by default. If your build lacks `lsp`, rebuild with `./tools/build-airr.rs core`.
2. Open the repository root as a **folder** in VS Code. Install [AirR](https://marketplace.visualstudio.com/items?itemName=airr.airr) from the workspace recommendations. If you missed the prompt, open **Extensions** and search for `@recommended` or `@id:airr.airr`.
3. Only trust a workspace whose contents you trust. In a trusted workspace the extension starts `airr lsp` when you open a local AirR file. In Restricted Mode you still get syntax highlighting.
4. If VS Code cannot find `airr`, open Settings and set `airr.server.path` to the absolute path of the executable, without the word `lsp`. Changing the path reconnects the client. With Remote SSH, install the extension and compiler on the workspace host and use a path on that host.

Syntax highlighting also works in notebook cells and for `.airrrc`. For the optional **AirR Lean 4** mode, open an `.airr-lean` file or select the mode manually. The Lean extension keeps its `.lean` association.

<details>
<summary>Build the extension from source</summary>

From the checkout root with Node.js and npm installed, run the following commands.

```sh
cd vscode-airr
npm install
npm run package
cd ..
```

In VS Code, open the Command Palette with **F1**, choose [**Extensions: Install from VSIX...**](https://code.visualstudio.com/docs/configure/extensions/extension-marketplace#_install-from-a-vsix) and select the new `airr-<version>.vsix` file in `target/`.

</details>

## Read the price calculation

Copy [change.airr](../examples/basics/change.airr) to `work/change.airr`. Open the copy, check that its language mode is **AirR**, and leave the original example alone. The following lines are already in the file.

```rust
unit_price := 12
quantity := 3
paid := 50
change := paid - unit_price * quantity
print(change)
```

Hover over `quantity` in the calculation. Expect `quantity: i64`. **Go to Definition** (F12) takes you to `quantity := 3`. Try **Go to References** (Shift+F12) there to find the calculation again. Press **F1** and run **AirR: Toggle Inlay Hints** to hide or show the small type labels beside the names.

## Preview Rust side by side

1. Put the cursor on `quantity := 3` in the AirR file. Press **F1** and choose **AirR: Preview Rust**. A read-only Rust editor opens beside the source. With the default settings, look for **Auto / Debug → Structured** in the status bar and `let quantity: i64 = 3;` in the preview.
2. If Auto Save is on, pause it for the experiment. In the **AirR** pane, replace 3 with 4 and leave the file unsaved. After a short delay the Rust pane shows `let quantity: i64 = 4;`.
3. In the **Rust** pane, put the cursor on the generated `let change` line and choose **AirR: Reveal AirR Source**. The cursor returns to the corresponding AirR calculation. Generated lines can share a source location.
4. From the checkout root in the integrated terminal, run the commands below. Save the AirR file and repeat. Restore your Auto Save preference.

```sh
airr check --offline work/change.airr
airr run --offline work/change.airr
```

| Moment | Live Rust preview | Terminal output | Why |
| --- | --- | --- | --- |
| Before the edit | `quantity: i64 = 3` | `14` | 50 − 12 × 3 |
| Before saving | `quantity: i64 = 4` | `14` | The terminal reads the saved file. |
| After saving | `quantity: i64 = 4` | `2` | Both now use 50 − 12 × 4. |

The live preview also uses unsaved changes in imported AirR files open in the same window. No executable is built by opening the preview.

## Preview TypeScript or C++

For breakpoints in `.airr` files, use the [C++ launch configuration](lldb.md#debug-airr-through-c). The [C++ guide](cpp.md) shows how to compile the generated sources and call exported functions.

Build the language server with the backends you need. For both, run `./tools/build-airr.rs core --ts --cpp` and point `airr.server.path` at the resulting executable. Reload the window if you replaced the running compiler.

Open an AirR file and select the preview icon in the editor title bar or run **AirR: Preview Generated Code**. The menu shows which backends the running compiler supports. With a preview focused, click its status bar item to switch files or choose **Preview options**.

- **AirR: Preview TypeScript** opens a script for the price calculation. A file with public functions and no script or main opens as a module with a `.d.ts` file. The options let you override that choice and select Portable, Browser or Bun.
- **AirR: Preview C++** opens the `.cpp` file. **Headers** exports root functions. To preserve public module namespaces, choose **Single file** for a standalone source, **Single file with headers** for one source plus headers, or **Split by module** for separate sources with shared headers. The status bar lists `.hpp` for C++ functions and `.h` for C exports when generated. Enter a path such as `orders::amount` to preview one entry, or clear the name to restore all entries.

**AirR: Reveal AirR Source** and **AirR: Copy Build Command** also work from generated declarations and headers.

## Choose a Rust representation

A [lowering](glossary.md#lowering) is how the compiler translates a program into a simpler representation. Focus the preview and run **AirR: Select Rust Lowering**. Choose any build options first, then select a mode.

| Mode | When to use it |
| --- | --- |
| **Auto** | Start here. The status bar shows which representation the compiler chose. |
| **Structured** | Follow names and control flow. Unsupported operations give a preview error. |
| **Checked IR** | Inspect Rust generated from the checked operations and blocks. |
| **Rust Module** | Inspect exported public functions. Available for eligible files without script statements. The change script has statements. |

For structured code, **Switch to Release** exposes **Choose integer rewrites**. Choose `direct` to keep expressions, `known` to apply known identities or `search` to search for and verify equivalent expressions. Hiding location comments keeps source navigation available.

Try **AirR: Compare Rust Lowerings**. Choose **Structured** on the left and **Checked IR** on the right. The diff captures one version of the source. Repeat the command to compare a later edit. Use **AirR: Preview Rust** from the source for a live view again.

To reproduce the chosen options outside VS Code, focus the Rust preview and run **AirR: Copy Build Command**. Save the inputs first, then review and run the copied command in a POSIX shell. For GPU code the preview shows the host side of the launch.

## What the language server provides

These actions use the current editor contents. Use the command names if your key bindings differ.

| Task | Try it |
| --- | --- |
| Complete a name | Use **Trigger Suggest** after `std::` for modules, `.` for methods or `$` for fields. Undo the experiment afterward. |
| Understand a call | Hover for the signature. Control type and argument labels separately with `airr.inlayHints.types` and `airr.inlayHints.parameters`. |
| Follow a symbol | Use **Go to Definition**, **Go to References** or **Go to Implementations**. A generic trait call may have several possible targets. |
| Explore a project | Find symbols in the file or workspace. **Show Call Hierarchy** on a function in [the orders example](../examples/basics/orders.airr) shows incoming and outgoing calls. |
| Format code | Use **Format Document** or **Format Selection**. If parsing fails the formatter leaves the text unchanged. See [format on save](#format-on-save). |

### Follow calls across files

Use **Ctrl+Shift+O** for the file outline and **Ctrl+T** to search workspace symbols. Open files take precedence over disk. The search skips ignored files, hidden directories, `target` and `node_modules` unless the file is open.

Press **Ctrl+F12** on a trait or method to find implementations. A concrete receiver can identify a single checked target. Generic bounds and `dyn` annotations can leave several candidates, including default methods. References follow resolved imports, aliases and re-exports. Unresolved calls may be missing from the call hierarchy.

For completion, try `xs.pu` after `xs := c(1, 2)` to find `push`. After `use std::gpu`, try `gpu.glo` to find `global_idx`. Chained calls and complex types can yield fewer suggestions.

## Diagnose a failed edit

In the calculation only, misspell `unit_price` as `unit_prcie`. The preview shows an error in Rust comments. Save the file and run `airr check --offline work/change.airr`. Expect `NameError` and a suggestion for `unit_price`. Fix the spelling, save and check again.

The server skips Cargo, native plugins, external solvers and device compilation. It does not publish compiler diagnostics to the Problems panel. Use `airr check` on saved files for diagnostics and [contract checks](by-example/05-contracts.md). For a machine-readable error, see [CLI diagnostics](tools.md#read-code-and-check-changes).

| Symptom | First check |
| --- | --- |
| Only syntax colors appear | Open **View → Output**, select **AirR**, then check workspace trust and `airr.server.path`. Run `lsp --help` with that same executable. |
| Formatting is missing or the preview rejects the first `//` comment in `change.airr` | An older compiler can still pass `airr lsp --help`. [Build the current compiler](../README.md#quick-start), point `airr.server.path` at the new executable and run **Developer: Reload Window**. |
| Preview command is missing | Focus a saved `.airr` file in AirR mode. The command targets file-backed editors. An untitled buffer or notebook cell only offers limited support. |
| Changes seem stale | Check whether you are viewing a comparison snapshot, another window or the terminal's saved copy. |
| Type labels are missing | Run **AirR: Toggle Inlay Hints** in the source pane. Incomplete code can limit what the server can infer. |

## Editor settings

### Inlay hints

`airr.inlayHints.enabled` controls both type and parameter hints. It defaults to on, as do `airr.inlayHints.types` and `airr.inlayHints.parameters`. **AirR: Toggle Inlay Hints** changes the current workspace setting, or the user setting when no workspace is open. If VS Code hides hints, turning them on overrides that preference for AirR only.

### Format on save

The formatter uses the current buffer and the editor's indentation settings. To match the CLI, add this block to your VS Code settings.

```json
{
    "[airr]": {
        "editor.formatOnSave": true,
        "editor.detectIndentation": false,
        "editor.insertSpaces": true,
        "editor.tabSize": 4
    }
}
```

In the terminal, use [`airr fmt --stdout`](tools.md#format-airr-files) to preview formatting or `airr fmt --check src` to check a directory without writing.

### Share the compiler cache on Linux

Run `airr server start` before opening the workspace to reuse standard library syntax across the editor and CLI. Use **Developer: Reload Window** to reconnect an open window. If the service stops, the editor continues locally with its open buffers. The CLI reads saved files.

The machine setting `airr.server.cacheSizeMB` defaults to `"auto"`. It uses 1/64 of effective memory, up to 4096 MiB, and shrinks under memory pressure. A positive integer sets a limit in MiB. Zero disables caching. Connected windows share the smallest explicit limit unless the service was started with `--cache-size-mb N`. The limit covers cached data. Open buffers, active checks and other process memory are separate.

Inspect `airr server status --json`. The counters `editorFunctionsReused` and `editorFunctionsChecked` track reuse and checks of top-level functions in open files. Only editor queries can reuse these results. CLI checks and Rust previews still check the source.
