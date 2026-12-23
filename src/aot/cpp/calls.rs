//! Checked call frames share an index table within one compiled entry.
//! Keep raw results in these frames so AirR can catch and propagate errors.
use super::*;

pub(super) const FUTURE: &str = r#"
#ifndef AIRR_CPP_FUTURE_V1
#define AIRR_CPP_FUTURE_V1
namespace airr {
// Execute on the waiting thread exactly once, including when the body throws.
template<class T> class Future {
    std::function<T()> start;
public:
    Future() = default;
    explicit Future(std::function<T()> run) : start(std::move(run)) {}
    Future(const Future&) = delete;
    Future& operator=(const Future&) = delete;
    Future(Future&&) = default;
    Future& operator=(Future&&) = default;
    T get() {
        if (!start) throw std::logic_error("empty or already awaited AirR future");
        auto run = std::exchange(start, {});
        return run();
    }
};
}
#endif
"#;

// Init-captures snapshot every argument, including a borrowed public input.
// The caller may mutate or destroy its original before awaiting this task.
pub(super) fn defer(ty: &str, name: &str, args: &[impl AsRef<str>]) -> String {
    let locals = (0..args.len())
        .map(|i| format!("arg{i}"))
        .collect::<Vec<_>>();
    let captures = locals
        .iter()
        .zip(args)
        .map(|(local, value)| format!("{local} = {}", value.as_ref()))
        .collect::<Vec<_>>();
    format!(
        "{ty}{{[{}] {{ return {name}({}); }}}}",
        captures.join(", "),
        locals.join(", ")
    )
}

impl Emitter {
    pub(super) fn future_type(&mut self, result: &str) -> String {
        self.includes.extend(["functional", "stdexcept", "utility"]);
        self.helpers.insert(FUTURE);
        format!("airr::Future<{result}>")
    }

    pub(super) fn frames(
        &mut self,
        project: &Project<'_>,
        program: &Checked,
    ) -> Result<(), String> {
        self.unit += 1;
        self.boundary = Boundary::Frame;
        self.frames.clear();
        let mut signatures = Vec::new();
        // Declare all members of a recursive group before emitting any body.
        for (index, frame) in program.functions.iter().enumerate() {
            if !frame.functions.is_empty() || frame.outputs.len() != 1 {
                return Err("BackendError  unsupported nested C++ call frame".into());
            }
            let mut ty = |id: usize| {
                let step = &frame.steps[id];
                self.ty(&step.ty).map_err(|why| fail(step, &why))
            };
            let result = ty(frame.outputs[0])?;
            let locals = names::locals(frame, project.cfg.cpp_debug);
            let args = frame.blocks[0]
                .arguments
                .iter()
                .map(|&id| ty(id).map(|name| format!("{name} {}", locals[id])))
                .collect::<Result<Vec<_>, _>>()?;
            let mut name = format!("airr_frame_{}_{index}", self.unit);
            if project.cfg.cpp_debug
                && let Some(id) = frame.frame_definition
            {
                let (_, f) = project.function(id);
                if names::check(f.name).is_ok() {
                    write!(name, "_{}", f.name).unwrap();
                }
            }
            let signature = format!("static {result} {name}({})", args.join(", "));
            self.frames.push(name);
            writeln!(self.code, "{signature};").unwrap();
            signatures.push((signature, locals));
        }
        for (frame, (signature, locals)) in program.functions.iter().zip(signatures) {
            if let Some(id) = frame.frame_definition {
                let (owner, f) = project.function(id);
                self.mark(&project.modules[owner].source, f.pos.line);
            }
            writeln!(self.code, "\n{signature} {{").unwrap();
            self.function(project, frame, HashSet::new(), locals)?;
        }
        Ok(())
    }
}
