//! Keep live values, including bigint, inside a single Bun process. Only
//! execution requests, display text and timing samples cross the JSON-lines transport.
use super::{Emitter, cli, quote, type_name};
use crate::{
    check::{self, ReplScope},
    modules::Project,
    repl::Mode,
    value::Ty,
};
use anyhow::{Context, Result, anyhow, ensure};
use rust_repl::{Report, SessionLost};
use std::{
    collections::{BTreeMap, VecDeque},
    fmt::Write as _,
    fs,
    io::{BufRead, BufReader, Write as _},
    process::{Child, ChildStdin, ChildStdout, Stdio},
    time::Duration,
};

const WORKER: &str = r#"
import { join } from "node:path";
let values = new Map<string, unknown>();
const send = console.log.bind(console);
const entry = join(import.meta.dir, "index.ts");
for await (const _ of console) {
  const next = new Map(values);
  const samples: number[] = [];
  let stdout = "", stderr = "", result = null, error = null;
  // Capture synchronous adapter output too, including module initialization.
  console.log = console.info = (...args) => { stdout += args.map(String).join(" ") + "\n"; };
  console.error = console.warn = (...args) => { stderr += args.map(String).join(" ") + "\n"; };
  try {
    const cell = await import(entry);
    result = await cell.run(next, console, Bun.nanoseconds, samples);
    values = next;
  } catch (e) {
    // Completed writes to existing bindings survive a runtime failure.
    // New names cannot escape a failed cell.
    for (const key of values.keys()) values.set(key, next.get(key));
    error = e instanceof Error ? e.message : String(e);
  } finally {
    // Drop just this cell, including failed imports. Retained closures and
    // futures hold their own references. Adapter modules stay initialized.
    delete require.cache[entry];
  }
  send(JSON.stringify({ stdout, stderr, result, error, samples }));
}
"#;

pub(crate) struct Worker {
    ts: Option<toml::Value>,
    dir: tempfile::TempDir,
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    types: BTreeMap<String, Ty>,
    checked: VecDeque<Box<str>>,
}

impl Drop for Worker {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Worker {
    pub(crate) fn start(mut ts: Option<toml::Value>) -> Result<Self> {
        // The REPL writes a temporary manifest. Resolve adapter paths against
        // the original project, just like local AirR dependencies.
        if let Some(bindings) = ts
            .as_mut()
            .and_then(|v| v.get_mut("bindings"))
            .and_then(toml::Value::as_table_mut)
        {
            for (_, spec) in bindings.iter_mut() {
                for key in ["api", "module"] {
                    if let Some(path) = spec.get_mut(key)
                        && let Some(s) = path.as_str()
                    {
                        *path = std::path::absolute(s)?.to_string_lossy().to_string().into();
                    }
                }
            }
        }
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("worker.ts"), WORKER)?;
        let mut child = cli::bun()
            .current_dir(dir.path())
            .args(["run", "./worker.ts"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .context("cannot run Bun")?;
        Ok(Self {
            ts,
            dir,
            input: child.stdin.take().unwrap(),
            output: BufReader::new(child.stdout.take().unwrap()),
            child,
            types: BTreeMap::new(),
            checked: VecDeque::new(),
        })
    }

    pub(crate) fn has_binding(&self, name: &str) -> bool {
        self.types.contains_key(name)
    }

    pub(crate) fn manifest(&self, mut manifest: toml::Table) -> toml::Table {
        if let Some(ts) = &self.ts {
            manifest.insert("ts".into(), ts.clone());
        }
        manifest
    }

    pub(crate) fn reset(&mut self) -> Result<()> {
        *self = Self::start(self.ts.clone())?;
        Ok(())
    }

    pub(crate) fn submit(
        &mut self,
        project: &Project<'_>,
        prior: usize,
        scope: &ReplScope,
        location: &dyn Fn(usize) -> (String, usize),
        mode: Mode,
    ) -> Result<Report> {
        let statements = &project.modules[0].file.script.statements;
        if statements.len() == prior {
            return Ok(Report::default());
        }
        let mut types = self.types.clone();
        let mut emitter = Emitter::default();
        emitter.body.push_str("export async function run(slots: Map<string, unknown>, console: { log(s: string): void, error(s: string): void }, now: () => number, samples: number[]): Promise<string | null> {\n");
        if mode.timed() {
            emitter.body.push_str("let started = 0;\n");
        }
        let mut result = "null".to_owned();
        // Check the whole cell before sending it. Emit statements separately
        // so writes before a failing assertion are visible on the next input.
        // Number functions locally so an unchanged cell generates the same
        // source independently of its position in the session history.
        for (i, statement) in statements[prior..].iter().enumerate() {
            ensure!(
                !statement.reference && statement.pattern.is_none(),
                "Bun REPL does not yet support references or destructuring"
            );
            let inputs = types
                .iter()
                .map(|(name, ty)| (name.as_str(), ty))
                .collect::<Vec<_>>();
            let index = prior + i;
            let (mut program, names, tail) =
                check::repl_range(project, index..index + 1, &inputs, scope)
                    .map_err(|e| anyhow!(e.at("<repl>")))?
                    .context("cannot retain this statement in the Bun REPL")?;
            for step in program
                .steps
                .iter_mut()
                .chain(program.functions.iter_mut().flat_map(|p| &mut p.steps))
            {
                if let Some(site) = &mut step.caller
                    && site.artifact_file.as_ref() == "<repl>"
                {
                    let site = std::rc::Rc::make_mut(site);
                    let (file, line) = location(site.pos.line);
                    site.pos.line = line;
                    site.artifact_file = file.into();
                }
                if step.artifact_source.as_ref() == "<repl>" {
                    let (file, line) = location(step.pos.line);
                    step.pos.line = line;
                    step.source = file.into();
                    step.artifact_source = step.source.clone();
                }
            }
            let locals = super::Locals::new(&program, true);
            let mut params = vec![];
            let mut args = vec![];
            for (id, (name, ty)) in program.blocks[0].arguments.iter().zip(inputs) {
                let ts = type_name(ty).context("unsupported Bun REPL input")?;
                params.push(format!("{}: {ts}", locals.names[*id]));
                args.push(format!("slots.get({}) as {ts}", quote(name)));
            }
            let output = &program.steps[program.outputs[0]].ty;
            let ret = type_name(output).context("unsupported Bun REPL result type")?;
            let (prefix, wait, ret) = if super::suspends(&program) {
                ("async ", "await ", format!("Promise<{ret}>"))
            } else {
                ("", "", ret)
            };
            writeln!(
                emitter.body,
                "{prefix}function cell{i}({}): {ret} {{",
                params.join(", ")
            )?;
            // Start after restoring slots, and stop after any await but
            // before writing back slots or formatting the result.
            if mode.timed() {
                emitter.body.push_str("started = now();\n");
            }
            emitter
                .function(&program, locals, true, None)
                .map_err(|e| anyhow!(e.at("<repl>")))?;
            emitter.body.push_str("}\n");
            if matches!(mode, Mode::TimeIt) {
                writeln!(
                    emitter.body,
                    "for (let run = 0; run < {}; run++) {{",
                    Mode::REPEATS
                )?;
            }
            writeln!(
                emitter.body,
                "const r{i} = {wait}cell{i}({});",
                args.join(", ")
            )?;
            if mode.timed() {
                emitter.body.push_str("samples.push(now() - started);\n");
            }
            for (j, name) in names.iter().enumerate() {
                let ty = &scope.types[name];
                // TS async calls accept only owned inputs. Their suspended
                // thunk can stay in a slot if its result can stay there too.
                let value = match ty {
                    Ty::Future(f) => &f.0.output,
                    other => other,
                };
                // Queue storage is a JS object in this worker. Keep the
                // checker's move rules, without needing a Rust destructor.
                let queue = matches!(value, Ty::Struct(s)
                    if matches!(s.0.name.as_str(), "Deque" | "PriorityQueue")
                        && s.0.fields.len() == 1
                        && matches!(s.0.fields[0].ty, Ty::RustObject(crate::value::RustObject::Container)));
                ensure!(
                    !value.carries_borrow()
                        && (!value.owns_resources() || queue)
                        && !value.needs_statement_cleanup()
                        && !matches!(value, Ty::Stream(_) | Ty::ByteView),
                    "Bun REPL cannot retain a borrowed value or resource, got {name}: {ty:?}"
                );
                types.insert(name.clone(), ty.clone());
                writeln!(emitter.body, "slots.set({}, r{i}[{j}]);", quote(name))?;
            }
            // Each repetition sees the completed writes of the last one.
            if matches!(mode, Mode::TimeIt) {
                emitter.body.push_str("}\n");
            }
            if matches!(mode, Mode::Eval | Mode::Time)
                && index + 1 == statements.len()
                && let Some(ty) = tail
                && ty != Ty::Null
            {
                result = if matches!(ty, Ty::Future(_)) {
                    quote("<pending Future>")
                } else {
                    emitter.display(&ty, &format!("r{i}[{}]", names.len()))
                };
            }
        }
        for name in &scope.moved {
            if types.remove(name).is_some() {
                writeln!(emitter.body, "slots.delete({});", quote(name))?;
            }
        }
        writeln!(emitter.body, "return {result};\n}}")?;
        self.prepare(emitter)?;
        let report = self.execute(mode)?;
        if report.error.is_none() {
            self.types = types;
        }
        Ok(report)
    }

    fn prepare(&mut self, emitter: Emitter) -> Result<()> {
        // Only self-contained modules have a complete cache key. Recheck
        // adapters, host types and inline TS against their current environment.
        const ENTRIES: usize = 16;
        const MAX_BYTES: usize = 64 * 1024;
        let dir = self.dir.path();
        let generated = emitter.expression_sites.is_empty();
        let mut code = emitter.product("", String::new());
        code.link(dir).map_err(anyhow::Error::msg)?;
        let cacheable = generated
            && code.source.len() <= MAX_BYTES
            && code.imports.is_empty()
            && !code.host_imports
            // An opaque slot can mention import("pkg").Type in its
            // parameter type without a corresponding runtime import.
            && !code.source.contains("import(");
        if cacheable && let Some(i) = self.checked.iter().position(|s| **s == code.source) {
            fs::write(dir.join("index.ts"), &code.source)?;
            let hit = self.checked.remove(i).unwrap();
            self.checked.push_back(hit);
            return Ok(());
        }
        cli::check_ts(dir, &code, false, std::path::Path::new(".")).map_err(anyhow::Error::msg)?;
        if cacheable {
            if self.checked.len() == ENTRIES {
                self.checked.pop_front();
            }
            self.checked.push_back(code.source.into_boxed_str());
        }
        Ok(())
    }

    fn execute(&mut self, mode: Mode) -> Result<Report> {
        #[derive(serde::Deserialize)]
        struct Reply {
            stdout: String,
            stderr: String,
            result: Option<String>,
            error: Option<String>,
            samples: Vec<u64>,
        }
        let lost = || SessionLost::new("Bun worker disconnected, use :reset");
        writeln!(self.input, "run").with_context(lost)?;
        self.input.flush().with_context(lost)?;
        let mut reply = String::new();
        ensure!(
            self.output.read_line(&mut reply).with_context(lost)? > 0,
            lost()
        );
        let _ = fs::remove_file(self.dir.path().join("index.ts"));
        let Reply {
            stdout,
            mut stderr,
            result,
            error,
            samples,
        } = serde_json::from_str(&reply).with_context(lost)?;
        if mode.timed() && error.is_none() {
            let runs = if matches!(mode, Mode::TimeIt) {
                Mode::REPEATS
            } else {
                1
            };
            ensure!(samples.len() == runs as usize, lost());
            let times = samples.into_iter().map(Duration::from_nanos);
            if runs == 1 {
                writeln!(stderr, "elapsed: {:?}", times.sum::<Duration>())?;
            } else {
                let min = times.clone().min().unwrap();
                let mean = times.sum::<Duration>() / runs;
                writeln!(stderr, "{runs} runs, min: {min:?}, mean: {mean:?}")?;
            }
        }
        Ok(Report {
            output: format!("{stdout}{stderr}"),
            stdout,
            stderr,
            result,
            error,
            ..Default::default()
        })
    }
}
