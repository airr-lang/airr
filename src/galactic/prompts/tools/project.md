Edit the draft directly. Run `airr galactic tool test --language rust` for Rust
or `airr galactic tool test` for AirR. Replace `test` with `check` to check
without running tests. Use `airr galactic tool diff` to see changes.
For a targeted check or query, write an array such as
`["check","PATH","--target","NAME"]` or `["query","outline","PATH"]`
to request.json with the draft-relative path, then run `airr galactic tool`.
If blocked, write why in blocked.md and stop.
