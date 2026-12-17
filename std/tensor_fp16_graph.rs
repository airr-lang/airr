//! Two FP16 matrices feed a single f32 product. The rest of the graph uses
//! the existing f32 shape rules, broadcasting and StableHLO emitter.
use super::super::Fp16;
#[cfg(feature = "tensor-ir")]
use super::super::{cuda, ir};
use super::{Error, Graph, HloTarget, Node, NumericRule, Spec, Tensor, TensorSpec};

#[derive(Clone, Default)]
pub struct Fp16Graph(Graph);

impl Fp16Graph {
    pub fn new(
        a: &TensorSpec<Fp16>,
        b: &TensorSpec<Fp16>,
        rest: &[&Spec],
        nodes: &[Node<'_>],
        result: usize,
    ) -> Result<Self, Error> {
        let Some((product, tail)) = nodes.split_first() else {
            return Err(Error::Shape("missing FP16 product".into()));
        };
        if !matches!(product.op.numeric, NumericRule::Matmul)
            || product.inputs != [0, 1]
            || tail.iter().any(|n| {
                !matches!(n.op.numeric, NumericRule::Add | NumericRule::Relu)
                    || n.inputs.iter().any(|&i| i < 2)
            })
        {
            return Err(Error::Shape(
                "expected FP16 matmul followed by f32 add or relu".into(),
            ));
        }
        // Only shape inference uses wide specs. No device input is converted.
        let (x, y) = (Spec::new(a.shape())?, Spec::new(b.shape())?);
        let mut inputs = vec![&x, &y];
        inputs.extend_from_slice(rest);
        if result < inputs.len() {
            return Err(Error::Shape("expected an f32 graph result".into()));
        }
        Graph::new(&inputs, nodes, result).map(Self)
    }

    pub fn output(&self) -> &Spec {
        self.0.output()
    }

    pub fn stablehlo(&self) -> String {
        let g = &self.0;
        g.emit_region(
            HloTarget::Fp16Product,
            0..g.inputs,
            0..g.nodes.len(),
            g.result,
        )
    }

    pub fn native(&self) -> Fp16Executable {
        Fp16Executable {
            graph: self.clone(),
            ..Default::default()
        }
    }

    #[cfg(feature = "tensor-ir")]
    pub fn tensor_ir(&self, ordinal: i32) -> Result<Fp16Executable, Error> {
        let g = &self.0;
        if g.specs.iter().any(|s| s.numel() == 0) {
            return Err(Error::Shape(
                "FP16 TensorIR requires nonempty tensors".into(),
            ));
        }
        let sites = g.nodes.iter().map(|n| n.location).collect();
        let gpu = ir::Gpu::compile(ordinal, Some(&self.stablehlo()), sites)?;
        Ok(Fp16Executable {
            graph: self.clone(),
            gpu: Some(std::rc::Rc::new(gpu)),
        })
    }
}

#[derive(Clone, Default)]
pub struct Fp16Executable {
    graph: Fp16Graph,
    #[cfg(feature = "tensor-ir")]
    gpu: Option<std::rc::Rc<ir::Gpu>>,
}

impl Fp16Executable {
    pub fn explain(&self) -> String {
        #[cfg(feature = "tensor-ir")]
        if let Some(gpu) = &self.gpu {
            return format!(
                "tensor_ir cuda:{} FP16 matmul, f32 accumulation",
                gpu.ordinal()
            );
        }
        "native cpu FP16 matmul, f32 accumulation".into()
    }

    pub fn run(
        &self,
        a: &Tensor<Fp16>,
        b: &Tensor<Fp16>,
        rest: &[&Tensor<f32>],
    ) -> Result<Tensor<f32>, Error> {
        #[cfg(feature = "tensor-ir")]
        if let Some(gpu) = &self.gpu {
            return self.launch(gpu, a, b, rest, None);
        }
        let (x, y) = (a.widen()?, b.widen()?);
        let mut inputs = vec![&x, &y];
        inputs.extend_from_slice(rest);
        self.graph.0.native().run(&inputs)
    }

    #[cfg(feature = "cuda-driver")]
    pub fn run_on(
        &self,
        a: &Tensor<Fp16>,
        b: &Tensor<Fp16>,
        rest: &[&Tensor<f32>],
        stream: &super::super::CudaStream,
    ) -> Result<Tensor<f32>, Error> {
        #[cfg(feature = "tensor-ir")]
        if let Some(gpu) = &self.gpu {
            return self.launch(gpu, a, b, rest, Some(stream));
        }
        let _ = (a, b, rest, stream);
        Err(Error::Backend(
            "CPU executable cannot use a CUDA stream".into(),
        ))
    }

    #[cfg(feature = "tensor-ir")]
    fn launch(
        &self,
        gpu: &ir::Gpu,
        a: &Tensor<Fp16>,
        b: &Tensor<Fp16>,
        rest: &[&Tensor<f32>],
        stream: Option<&cuda::CudaStream>,
    ) -> Result<Tensor<f32>, Error> {
        let g = &self.graph.0;
        let shapes = [a.shape(), b.shape()]
            .into_iter()
            .chain(rest.iter().map(|t| t.shape()));
        if shapes.ne(g.specs[..g.inputs].iter().map(|s| s.shape())) {
            return Err(Error::Shape(
                "FP16 product inputs do not match trace".into(),
            ));
        }
        let mut bindings = cuda::Bindings::new(stream)?;
        bindings.check(a)?;
        bindings.check(b)?;
        let mut inputs = vec![ir::Input::Half(a), ir::Input::Half(b)];
        for x in rest {
            bindings.check(x)?;
            inputs.push(ir::Input::Float(x));
        }
        let (_, resident) = cuda::launch_device(a.device(), gpu.ordinal(), stream)?;
        gpu.launch_typed(inputs.into_iter(), g.output(), stream, false)?
            .publish(g.output(), resident)
    }
}
