//! Late device binding for pure, fixed-shape f32 graphs. Calibration never
//! reads caller values. Only the selected plan sees the actual arguments.
use super::super::{CudaStream, Device, cuda};
use super::{Backend, Error, Executable, Graph, NumericRule, Tensor, schedule};
use std::cell::{Cell, RefCell};
use std::fmt::Write;
use std::rc::Rc;
use std::time::Instant;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Policy {
    Input,
    Latency,
}

struct Selection {
    input: Device,
    ordinal: i32,
    executable: Executable,
    report: String,
    calls: usize,
}

pub(super) struct Dispatch {
    policy: Policy,
    plans: RefCell<Vec<Selection>>,
    last: Cell<usize>,
}

impl Graph {
    fn dispatch(&self, policy: Policy) -> Executable {
        Executable {
            graph: self.clone(),
            backend: Backend::Dispatch(Rc::new(Dispatch {
                policy,
                plans: RefCell::default(),
                last: Cell::new(0),
            })),
        }
    }

    pub fn on_input(&self) -> Executable {
        self.dispatch(Policy::Input)
    }

    pub fn latency(&self) -> Executable {
        self.dispatch(Policy::Latency)
    }
}

impl Dispatch {
    pub(super) fn explain(&self) -> String {
        if let Some(selected) = self.plans.borrow().get(self.last.get()) {
            return format!("{}\ncalls={}", selected.report, selected.calls);
        }
        let policy = match self.policy {
            Policy::Input => "input device",
            Policy::Latency => "auto policy=latency",
        };
        format!("{policy}, waiting for first inputs")
    }

    pub(super) fn run(
        &self,
        g: &Graph,
        inputs: &[&Tensor<f32>],
        stream: Option<&CudaStream>,
    ) -> Result<Tensor<f32>, Error> {
        // Shape validation by Executable precedes selection, including cache hits.
        let (ordinal, resident) = cuda::placement(inputs, None, -1, stream)?;
        let input = inputs[0].device();
        if self.policy == Policy::Input && !resident && stream.is_some() {
            return Err(Error::Backend(
                "CPU executable cannot use a CUDA stream".into(),
            ));
        }
        let mut plans = self.plans.borrow_mut();
        let index = match plans
            .iter()
            .position(|p| p.input == input && p.ordinal == ordinal)
        {
            Some(i) => i,
            None => {
                let (executable, report) = match self.policy {
                    Policy::Input => {
                        let exec = if resident {
                            g.tensor_ir(ordinal)?
                        } else {
                            g.native()
                        };
                        let report = format!("follow input {input}\n{}", exec.description());
                        (exec, report)
                    }
                    Policy::Latency => select(g, input, ordinal, stream)?,
                };
                plans.push(Selection {
                    input,
                    ordinal,
                    executable,
                    report,
                    calls: 0,
                });
                plans.len() - 1
            }
        };
        self.last.set(index);
        let selected = &mut plans[index];
        selected.calls += 1;
        execute(&selected.executable, inputs, stream)
    }
}

fn execute(
    exec: &Executable,
    inputs: &[&Tensor<f32>],
    stream: Option<&CudaStream>,
) -> Result<Tensor<f32>, Error> {
    match stream {
        Some(s) if !matches!(exec.backend, Backend::Native) => exec.run_on(inputs, s),
        _ => exec.run(inputs),
    }
}

// One maximal TensorIR partition, plus an alternative keeping a prefix
// or suffix on the host. Avoid exponential enumeration of arbitrary cuts.
fn partitions(g: &Graph) -> Vec<Vec<bool>> {
    let gpu: Vec<_> = g.nodes.iter().map(schedule::supported).collect();
    let mut plans = vec![vec![false; gpu.len()]];
    let Some(first) = gpu.iter().position(|&x| x) else {
        return plans;
    };
    let last = gpu.iter().rposition(|&x| x).unwrap();
    plans.push(gpu.clone());
    if first < last {
        let mut split = gpu;
        // Keep matmul on the device when possible. For an elementwise chain
        // compare host preprocessing followed by a device suffix.
        if g.nodes[first].op.numeric == NumericRule::Matmul {
            split[last] = false;
        } else {
            split[first] = false;
        }
        plans.push(split);
    }
    plans
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Cpu,
    Gpu,
    Mixed,
}

impl Kind {
    fn of(placement: &[bool]) -> Self {
        if !placement.contains(&true) {
            Self::Cpu
        } else if !placement.contains(&false) {
            Self::Gpu
        } else {
            Self::Mixed
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Cpu => "cpu",
            Self::Gpu => "gpu",
            Self::Mixed => "mixed",
        }
    }
}

const SAMPLES: usize = 5;

#[derive(Clone, Copy)]
struct Timing {
    kind: Kind,
    median: u128,
    deviation: u128,
}

impl Timing {
    fn new(kind: Kind, mut times: [u128; SAMPLES]) -> Self {
        times.sort_unstable();
        let median = times[SAMPLES / 2];
        let mut errors = times.map(|t| t.abs_diff(median));
        errors.sort_unstable();
        Self {
            kind,
            median,
            deviation: errors[SAMPLES / 2],
        }
    }

    fn beats(self, incumbent: Self) -> bool {
        self.median + self.deviation < incumbent.median.saturating_sub(incumbent.deviation)
    }
}

// Prefer the input device when single-device times overlap. A mixed plan
// must beat the best single-device time outside the observed dispersion.
fn winner(times: &[Timing], input: Device) -> usize {
    let preferred = if input == Device::Cpu {
        Kind::Cpu
    } else {
        Kind::Gpu
    };
    let mut best = times.iter().position(|t| t.kind == preferred).unwrap_or(0);
    for (i, t) in times.iter().enumerate() {
        if t.kind != Kind::Mixed && t.beats(times[best]) {
            best = i;
        }
    }
    for (i, t) in times.iter().enumerate() {
        if t.kind == Kind::Mixed
            && t.beats(times[best])
            && times
                .iter()
                .filter(|s| s.kind != Kind::Mixed)
                .all(|s| t.beats(*s))
        {
            best = i;
        }
    }
    best
}

struct Candidate {
    kind: Kind,
    exec: Executable,
    compile_ns: u128,
    first_ns: u128,
    samples: [u128; SAMPLES],
}

impl Candidate {
    fn sample(
        &self,
        inputs: &[&Tensor<f32>],
        stream: Option<&CudaStream>,
    ) -> Result<(Tensor<f32>, u128), Error> {
        let start = Instant::now();
        let result = execute(&self.exec, inputs, stream)?;
        result.wait_for_result()?;
        Ok((result, start.elapsed().as_nanos()))
    }
}

fn select(
    g: &Graph,
    input: Device,
    ordinal: i32,
    stream: Option<&CudaStream>,
) -> Result<(Executable, String), Error> {
    let start = Instant::now();
    let mut report = format!("auto policy=latency input={input}");
    // Alternative implementations need not have the same internal nodes.
    // Only the positional inputs and final output are shared.
    let cpu_graph = g.selected("cpu");
    let gpu_graph = g.selected("tensor_ir");
    let mut layouts = partitions(gpu_graph);
    layouts[0] = vec![false; cpu_graph.nodes.len()];
    let configured = std::env::var_os("AIRR_TENSOR_IR_RUNTIME").is_some()
        && std::env::var_os("AIRR_TENSOR_IR_BUILD").is_some();
    let only_cpu = |reason: &str| -> Result<_, Error> {
        let cpu = if input == Device::Cpu {
            g.native()
        } else {
            cpu_graph.partition(
                cuda::Device::open(ordinal)?,
                &layouts[0],
                vec![false; cpu_graph.specs.len()],
                Some(input),
            )?
        };
        let text = format!(
            "{report}\nselected=cpu reason={reason}\n{}",
            cpu.description()
        );
        Ok((cpu, text))
    };
    if layouts.len() == 1 || g.output().numel() == 0 {
        return only_cpu("no eligible GPU work");
    }
    if !configured {
        return only_cpu("TensorIR is not configured");
    }
    let device = match cuda::Device::open(ordinal) {
        Ok(d) if d.capability == (12, 1) => d,
        Ok(_) => return only_cpu("TensorIR requires compute 12.1"),
        Err(e) if input == Device::Cpu => return only_cpu(&format!("CUDA unavailable ({e})")),
        Err(e) => return Err(e),
    };

    // Compile all plans before running any probes. Never turn a compilation,
    // numerical or execution failure into an implicit retry on another device.
    let mut candidates = Vec::new();
    for layout in layouts {
        let kind = Kind::of(&layout);
        let compile = Instant::now();
        let exec = if kind == Kind::Cpu && input == Device::Cpu {
            g.native()
        } else {
            let graph = if kind == Kind::Cpu {
                cpu_graph
            } else {
                gpu_graph
            };
            graph.partition(
                device.clone(),
                &layout,
                vec![false; graph.specs.len()],
                Some(input),
            )?
        };
        candidates.push(Candidate {
            kind,
            exec,
            compile_ns: compile.elapsed().as_nanos(),
            first_ns: 0,
            samples: [0; SAMPLES],
        });
    }

    let scratch = g.specs[..g.inputs]
        .iter()
        .map(|spec| {
            let value = spec.clone().filled(1.0)?;
            if input == Device::Cpu {
                Ok(value)
            } else {
                value.to_device(ordinal)
            }
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let args: Vec<_> = scratch.iter().collect();
    let mut reference: Option<Tensor<f32>> = None;
    for c in &mut candidates {
        let (result, first) = c.sample(&args, stream)?;
        c.first_ns = first;
        if result.device() != input || result.spec() != g.output() {
            return Err(Error::Backend(
                "latency candidate changed the output signature".into(),
            ));
        }
        // Validation downloads are outside all timed intervals.
        let actual = result.to_cpu()?;
        if let Some(expected) = &reference {
            if !actual
                .as_slice()
                .iter()
                .zip(expected.as_slice())
                .all(|(a, b)| a.to_bits() == b.to_bits() || a.is_nan() && b.is_nan())
            {
                return Err(Error::Backend(format!(
                    "{} latency probe disagrees with native CPU",
                    c.kind.name()
                )));
            }
        } else {
            reference = Some(actual);
        }
    }
    // Rotate the starting point to reduce order and warm-cache bias.
    for round in 0..SAMPLES {
        for i in 0..candidates.len() {
            let index = (round + i) % candidates.len();
            let c = &mut candidates[index];
            c.samples[round] = c.sample(&args, stream)?.1;
        }
    }
    let mut times = Vec::new();
    for (i, c) in candidates.iter().enumerate() {
        let t = Timing::new(c.kind, c.samples);
        write!(
            report,
            "\ncandidate={i} {} compile_ns={} first_ns={} median_ns={} mad_ns={}\n{}",
            c.kind.name(),
            c.compile_ns,
            c.first_ns,
            t.median,
            t.deviation,
            c.exec.description()
        )
        .unwrap();
        times.push(t);
    }
    let best = winner(&times, input);
    let selected = candidates.swap_remove(best);
    write!(
        report,
        "\nselected={} candidate={best} reason=latency samples={SAMPLES} search_ns={}",
        selected.kind.name(),
        start.elapsed().as_nanos()
    )
    .unwrap();
    Ok((selected.exec, report))
}
