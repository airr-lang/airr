Pass a JSON array of strings as `args` to the `airr` tool. For a task request
you can also write it to `request.json` and run `airr galactic request`.
Use real task IDs. Use `["status"]` for a summary, `["status","--full"]` for
dependencies and `["read","t-001"]` or `["graph","t-001"]` for one task.
Use OpenCode Read with a small limit for specific examples or definitions.
Use rg or grep to search the project.
When separate project drafts are available, use the airr tool with
`["project","check","--target","NAME"]`,
`["project","check","--all-targets"]`, `["project","test","--language","rust"]`
or `["project","query","search","NAME","--root","materials/shared/airr-public"]`.
Keep task checks and submissions on the assigned task IDs.
