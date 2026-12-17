//! A view holds one immutable version of its backing tensor. Writing through
//! a layout returns a fresh version, including every untouched padding byte.
use super::{Access, Device, Element, Error, Layout, Storage, Tensor, TensorSpec};
use std::fmt::Write;

impl Default for Layout {
    fn default() -> Self {
        Self::dense::<u8>(&[0]).expect("empty layout")
    }
}

impl Layout {
    /// Strides count elements. The byte offset is checked against the actual
    /// element type and storage only at binding, never rounded down.
    pub fn make(shape: &[i64], strides: &[i64], byte_offset: i64) -> Result<Self, Error> {
        let offset = usize::try_from(byte_offset)
            .map_err(|_| Error::Shape("negative byte offset".into()))?;
        let layout = Self::strided::<u8>(shape, strides, offset)?;
        layout.cosize()?;
        Ok(layout)
    }

    pub fn cosize(&self) -> Result<i64, Error> {
        if self.numel() == 0 {
            return Ok(0);
        }
        self.shape()
            .iter()
            .zip(self.strides())
            .try_fold(1i64, |span, (&n, &s)| {
                (n - 1)
                    .checked_mul(s)
                    .and_then(|v| span.checked_add(v))
                    .ok_or(Error::Overflow("layout span"))
            })
    }

    pub fn offset(&self, index: &[i64]) -> Result<i64, Error> {
        if self.shape().len() != index.len() {
            return Err(Error::Shape("layout coordinate rank mismatch".into()));
        }
        let mut offset = 0i64;
        for ((&i, &n), &step) in index.iter().zip(self.shape()).zip(self.strides()) {
            if !(0..n).contains(&i) {
                return Err(Error::Shape(format!("layout index {i} outside 0..{n}")));
            }
            offset = i
                .checked_mul(step)
                .and_then(|v| offset.checked_add(v))
                .ok_or(Error::Overflow("layout offset"))?;
        }
        Ok(offset)
    }

    pub fn row_major(&self) -> bool {
        if self.numel() == 0 {
            return true;
        }
        let mut stride = 1;
        for (&n, &step) in self.shape().iter().zip(self.strides()).rev() {
            if n > 1 && step != stride {
                return false;
            }
            stride *= n;
        }
        true
    }

    pub fn transpose(&self) -> Result<Self, Error> {
        let n = self.shape().len();
        if n < 2 {
            return Err(Error::Shape("transpose requires at least two axes".into()));
        }
        let mut shape = self.shape().to_vec();
        let mut strides = self.strides().to_vec();
        shape.swap(n - 2, n - 1);
        strides.swap(n - 2, n - 1);
        Self::strided::<u8>(&shape, &strides, self.byte_offset())
    }

    /// Reshape may split a contiguous run of axes but cannot merge across a
    /// physical gap. Singleton axes have no effect on a run's step.
    pub fn reshape(&self, shape: &[i64]) -> Result<Self, Error> {
        let dense = Self::dense::<u8>(shape)?;
        if dense.numel() != self.numel() {
            return Err(Error::Shape("reshape changes element count".into()));
        }
        let mut strides = dense.strides().to_vec();
        if self.numel() > 1 {
            let mismatch = || {
                Error::Shape(
                    "reshape crosses a stride boundary, call layout.contiguous first".into(),
                )
            };
            let mut runs: Vec<(i64, i64)> = vec![];
            for (&n, &step) in self.shape().iter().zip(self.strides()).rev() {
                if n == 1 {
                    continue;
                }
                if let Some((count, base)) = runs.last_mut()
                    && count.checked_mul(*base) == Some(step)
                {
                    *count *= n;
                } else {
                    runs.push((n, step));
                }
            }
            let mut run = 0;
            let mut used = 1i64;
            for (dim, stride) in shape.iter().zip(&mut strides).rev() {
                if *dim == 1 {
                    continue;
                }
                let &(count, base) = runs.get(run).ok_or_else(mismatch)?;
                *stride = used
                    .checked_mul(base)
                    .ok_or(Error::Overflow("reshape stride"))?;
                used *= dim;
                if count % used != 0 {
                    return Err(mismatch());
                }
                if count == used {
                    run += 1;
                    used = 1;
                }
            }
        }
        Self::strided::<u8>(shape, &strides, self.byte_offset())
    }

    pub fn slice<T: Element>(
        &self,
        origin: &[i64],
        shape: &[i64],
        steps: &[i64],
    ) -> Result<Self, Error> {
        let rank = self.shape().len();
        if [origin.len(), shape.len(), steps.len()] != [rank; 3] {
            return Err(Error::Shape("slice rank mismatch".into()));
        }
        let mut strides = Vec::with_capacity(rank);
        for axis in 0..rank {
            let (start, n, step, bound) =
                (origin[axis], shape[axis], steps[axis], self.shape()[axis]);
            if start < 0
                || start > bound
                || n < 0
                || step <= 0
                || (n > 0 && (start == bound || n - 1 > (bound - start - 1) / step))
            {
                return Err(Error::Shape(format!(
                    "slice outside parent or nonpositive step on axis {axis}"
                )));
            }
            strides.push(
                step.checked_mul(self.strides()[axis])
                    .ok_or(Error::Overflow("slice stride"))?,
            );
        }
        let offset = if shape.contains(&0) {
            self.byte_offset()
        } else {
            (self.offset(origin)? as usize)
                .checked_mul(size_of::<T>())
                .and_then(|n| self.byte_offset().checked_add(n))
                .ok_or(Error::Overflow("slice byte offset"))?
        };
        Self::strided::<T>(shape, &strides, offset)
    }

    pub fn local_tile<T: Element>(&self, index: &[i64], shape: &[i64]) -> Result<Self, Error> {
        if index.len() != self.shape().len() || shape.len() != index.len() {
            return Err(Error::Shape("tile rank mismatch".into()));
        }
        let mut start = Vec::new();
        let mut valid = Vec::new();
        for ((&i, &width), &n) in index.iter().zip(shape).zip(self.shape()) {
            if i < 0 || width <= 0 {
                return Err(Error::Shape("invalid tile index or extent".into()));
            }
            let x = i
                .checked_mul(width)
                .ok_or(Error::Overflow("tile origin"))?
                .min(n);
            start.push(x);
            valid.push(width.min(n - x));
        }
        self.slice::<T>(&start, &valid, &vec![1; index.len()])
    }

    // Both arguments are validated against the same typed storage. Ranges
    // are half-open. A residue test also separates interleaved even/odd lanes.
    fn disjoint<T: Element>(&self, other: &Self) -> Result<bool, Error> {
        let a = self.byte_range::<T>()?;
        let b = other.byte_range::<T>()?;
        if a.is_empty() || b.is_empty() || a.end <= b.start || b.end <= a.start {
            return Ok(true);
        }
        let mut gcd = 0;
        for l in [self, other] {
            for (&n, &step) in l.shape().iter().zip(l.strides()) {
                if n <= 1 {
                    continue;
                }
                let mut k = step;
                while k != 0 {
                    (gcd, k) = (k, gcd % k);
                }
            }
        }
        let delta = a.start.abs_diff(b.start) / size_of::<T>();
        if gcd != 0 && !delta.is_multiple_of(gcd as usize) {
            return Ok(true);
        }
        // Small irregular layouts can have holes that the interval and GCD
        // tests cannot separate. Fail closed for a large ambiguous overlap.
        if self.numel().saturating_add(other.numel()) > 65536 {
            return Ok(false);
        }
        let indices = |l: &Self| {
            (0..l.numel())
                .map(|i| l.index::<T>(i).unwrap())
                .collect::<std::collections::BTreeSet<_>>()
        };
        Ok(indices(self).is_disjoint(&indices(other)))
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct TileView<T> {
    pub(super) base: Tensor<T>,
    layout: Layout,
}

impl<T: Element> Default for TileView<T> {
    fn default() -> Self {
        Self {
            base: Tensor::default(),
            layout: Layout::default(),
        }
    }
}

impl<T: Element> TileView<T> {
    pub fn new(base: &Tensor<T>, layout: &Layout) -> Result<Self, Error> {
        layout.validate::<T>(base.numel() * size_of::<T>(), Access::Read)?;
        Ok(Self {
            base: base.clone(),
            layout: layout.clone(),
        })
    }
    pub fn layout(&self) -> &Layout {
        &self.layout
    }
    pub fn dtype(&self) -> &'static str {
        T::DTYPE
    }
    pub fn ndim(&self) -> usize {
        self.shape().len()
    }
    pub fn strides(&self) -> &[i64] {
        self.layout.strides()
    }
    pub fn shape(&self) -> &[i64] {
        self.layout.shape()
    }
    pub fn numel(&self) -> usize {
        self.layout.numel()
    }
    pub fn device(&self) -> Device {
        self.base.device()
    }
    pub fn transpose(&self) -> Result<Self, Error> {
        Self::new(&self.base, &self.layout.transpose()?)
    }
    pub fn reshape(&self, shape: &[i64]) -> Result<Self, Error> {
        Self::new(&self.base, &self.layout.reshape(shape)?)
    }
    pub fn slice(
        &self,
        origin: &[i64],
        shape: &[i64],
        steps: Option<&[i64]>,
    ) -> Result<Self, Error> {
        let unit;
        let steps = if let Some(s) = steps {
            s
        } else {
            unit = vec![1; shape.len()];
            &unit
        };
        Self::new(&self.base, &self.layout.slice::<T>(origin, shape, steps)?)
    }
    pub fn local_tile(&self, index: &[i64], shape: &[i64]) -> Result<Self, Error> {
        Self::new(&self.base, &self.layout.local_tile::<T>(index, shape)?)
    }

    pub fn get(&self, coord: &[i64]) -> Result<T, Error> {
        let index =
            self.layout.byte_offset() / size_of::<T>() + self.layout.offset(coord)? as usize;
        Ok(self.base.host_slice()?[index])
    }

    /// Explicit packing is required when the next operation needs dense data.
    pub fn contiguous(&self, bin: &str) -> Result<Tensor<T>, Error> {
        let spec = TensorSpec::new(self.shape())?;
        if self.numel() == 0 {
            return self.empty(spec);
        }
        if self.layout.row_major()
            && self.layout.byte_offset() == 0
            && self.numel() == self.base.numel()
        {
            return Ok(Tensor {
                spec,
                data: self.base.data.clone(),
            });
        }
        self.copy(None, &spec, spec.layout(), bin)
    }

    pub fn copy_into(
        &self,
        dst: &Tensor<T>,
        layout: &Layout,
        bin: &str,
    ) -> Result<Tensor<T>, Error> {
        if self.device() != dst.device() {
            return Err(Error::Backend(
                "layout.copy requires the same device".into(),
            ));
        }
        if layout.shape() != self.shape() {
            return Err(Error::Shape(
                "layout.copy requires equal logical shapes".into(),
            ));
        }
        layout.validate::<T>(dst.numel() * size_of::<T>(), Access::Write)?;
        let shared = match (&self.base.data, &dst.data) {
            (Storage::Host(a), Storage::Host(b)) => std::sync::Arc::ptr_eq(a, b),
            #[cfg(feature = "cuda-driver")]
            (Storage::Cuda(a), Storage::Cuda(b)) => a == b,
            #[cfg(feature = "cuda-driver")]
            _ => false,
        };
        if shared && !self.layout.disjoint::<T>(layout)? {
            return Err(Error::Shape(
                "layout.copy source and destination may overlap".into(),
            ));
        }
        if self.numel() == 0 {
            return Ok(dst.clone());
        }
        self.copy(Some(dst), dst.spec(), layout, bin)
    }

    fn empty(&self, spec: TensorSpec<T>) -> Result<Tensor<T>, Error> {
        match &self.base.data {
            Storage::Host(_) => spec.bind(vec![]),
            #[cfg(feature = "cuda-driver")]
            Storage::Cuda(buffer) => buffer.empty(&spec),
        }
    }

    fn copy(
        &self,
        dst: Option<&Tensor<T>>,
        spec: &TensorSpec<T>,
        target: &Layout,
        _bin: &str,
    ) -> Result<Tensor<T>, Error> {
        match &self.base.data {
            Storage::Host(data) => {
                let mut result = match dst {
                    Some(x) => x.clone(),
                    None => spec.clone().filled(T::default())?,
                };
                let out = result.host_mut()?;
                for i in 0..self.numel() {
                    out[target.index::<T>(i).unwrap()] = data[self.layout.index::<T>(i).unwrap()];
                }
                Ok(result)
            }
            #[cfg(feature = "simt")]
            Storage::Cuda(_) => self.device_copy(dst, spec, target, _bin),
            #[cfg(all(feature = "cuda-driver", not(feature = "simt")))]
            Storage::Cuda(_) => Err(Error::Backend("device layout copy requires SIMT".into())),
        }
    }
}

/// Shared ABI for checked SIMT loads and strided copy. Arguments follow
/// ordinary kernel parameters. Shapes and strides never enter MLIR as text.
pub struct ViewMap;

#[cfg(feature = "simt")]
struct CopyBinding {
    bytes: usize,
    count: usize,
    source: [i64; 6],
    target: [i64; 6],
}

impl ViewMap {
    pub const COPY_THREADS: u32 = 128;
    pub const COPY_LANES: usize = 4;

    

    // The image cache knows the kernel, never the addresses of this launch.
    // Rebind both layouts before looking it up, including on a cache hit.
    #[cfg(feature = "simt")]
    fn bind_copy<T: Element>(
        src: &Layout,
        dst: &Layout,
        input: u64,
        output: u64,
    ) -> Result<CopyBinding, Error> {
        let source = Self::slots::<T>(src)?;
        let target = Self::slots::<T>(dst)?;
        let count = src.numel();
        let bytes = size_of::<T>();
        let vector = Self::COPY_LANES * bytes;
        let aligned = |layout: &Layout, address: u64| {
            layout.row_major()
                && layout.byte_offset().is_multiple_of(vector)
                && address.is_multiple_of(vector as u64)
        };
        if bytes == 4
            && count != 0
            && count.is_multiple_of(Self::COPY_LANES)
            && aligned(src, input)
            && aligned(dst, output)
        {
            let count = count / Self::COPY_LANES;
            let packed = |layout: &Layout| {
                [
                    (layout.byte_offset() / vector) as i64,
                    count as i64,
                    1,
                    1,
                    0,
                    0,
                ]
            };
            return Ok(CopyBinding {
                bytes: vector,
                count,
                source: packed(src),
                target: packed(dst),
            });
        }
        Ok(CopyBinding {
            bytes,
            count,
            source,
            target,
        })
    }

    #[cfg(feature = "simt")]
    pub(super) fn slots<T: Element>(layout: &Layout) -> Result<[i64; 6], Error> {
        if layout.shape().len() > 3 {
            return Err(Error::Shape("CUDA views support at most three axes".into()));
        }
        let mut fields = [
            (layout.byte_offset() / size_of::<T>()) as i64,
            1,
            1,
            0,
            0,
            0,
        ];
        for (i, (&n, &s)) in layout
            .shape()
            .iter()
            .zip(layout.strides())
            .rev()
            .enumerate()
        {
            if i < 2 {
                fields[i + 1] = n;
            }
            fields[i + 3] = s;
        }
        Ok(fields)
    }

    pub fn params(prefix: &str) -> String {
        (0..6)
            .map(|i| format!("%{prefix}_{i}: i64"))
            .collect::<Vec<_>>()
            .join(", ")
    }

    pub fn emit(text: &mut String, prefix: &str, id: &str, index: &str) -> String {
        let p = format!("%{prefix}");
        let v = format!("%map{id}");
        writeln!(
            text,
            "    {v}x = llvm.urem {index}, {p}_1 : i64
    {v}q = llvm.udiv {index}, {p}_1 : i64
    {v}y = llvm.urem {v}q, {p}_2 : i64
    {v}z = llvm.udiv {v}q, {p}_2 : i64
    {v}a = llvm.mul {v}x, {p}_3 : i64
    {v}b = llvm.mul {v}y, {p}_4 : i64
    {v}c = llvm.mul {v}z, {p}_5 : i64
    {v}i = llvm.add {p}_0, {v}a : i64
    {v}j = llvm.add {v}i, {v}b : i64
    {v}k = llvm.add {v}j, {v}c : i64"
        )
        .unwrap();
        format!("{v}k")
    }

    pub fn copy_mlir(bytes: usize) -> String {
        let ty = match bytes {
            1 => "i8",
            2 => "i16",
            4 => "i32",
            8 => "i64",
            16 => "vector<4xi32>",
            _ => unreachable!("scalar width"),
        };
        let mut text=format!("module {{
  llvm.func @airr_layout(%src: !llvm.ptr<1>, %dst: !llvm.ptr<1>, %n: i64, {}, {}) attributes {{nvvm.kernel}} {{
    %b = nvvm.read.ptx.sreg.ctaid.x : i32
    %t = nvvm.read.ptx.sreg.tid.x : i32
    %w = nvvm.read.ptx.sreg.ntid.x : i32
    %block = llvm.zext %b : i32 to i64
    %thread = llvm.zext %t : i32 to i64
    %width = llvm.zext %w : i32 to i64
    %base = llvm.mul %block, %width : i64
    %i = llvm.add %base, %thread : i64
    %valid = llvm.icmp \"ult\" %i, %n : i64
    llvm.cond_br %valid, ^copy, ^done
  ^copy:
",Self::params("s"),Self::params("d"));
        let src = Self::emit(&mut text, "s", "s", "%i");
        let dst = Self::emit(&mut text, "d", "d", "%i");
        writeln!(
            text,
            "    %in = llvm.getelementptr %src[{src}] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, {ty}
    %out = llvm.getelementptr %dst[{dst}] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, {ty}
    %value = llvm.load %in : !llvm.ptr<1> -> {ty}
    llvm.store %value, %out : {ty}, !llvm.ptr<1>
    llvm.br ^done
  ^done:
    llvm.return
  }}
}}"
        )
        .unwrap();
        text
    }
}

#[cfg(feature = "simt")]
impl<T: Element> TileView<T> {
    fn device_copy(
        &self,
        dst: Option<&Tensor<T>>,
        spec: &TensorSpec<T>,
        target: &Layout,
        bin: &str,
    ) -> Result<Tensor<T>, Error> {
        use super::{
            cuda::{self, KernelArg},
            simt,
        };
        let (ordinal, _) = cuda::placement(&[&self.base], dst, -1, None)?;
        let device = cuda::Device::open(ordinal)?;
        if device.capability != (12, 1) {
            return Err(Error::Backend("layout.copy requires compute 12.1".into()));
        }
        let current = device.enter()?;
        let stream = current.stream(None)?;
        let input = stream.bind(&self.base)?;
        let mut out = stream.output(spec)?;
        let binding =
            ViewMap::bind_copy::<T>(&self.layout, target, input.address(), out.address())?;
        let blocks = i32::try_from(binding.count.div_ceil(ViewMap::COPY_THREADS as usize))
            .map_err(|_| Error::Overflow("layout.copy grid"))?;
        let image = simt::compile(&ViewMap::copy_mlir(binding.bytes), bin)?;
        let module = stream.load_kernel(&image, c"airr_layout")?;
        let mut tails = vec![];
        if let Some(old) = dst
            && old.numel() != self.numel()
        {
            tails.push((0, stream.bind(old)?, 0));
        }
        let mut slots = vec![
            KernelArg::Pointer(input.address()),
            KernelArg::Pointer(out.address()),
            KernelArg::I64(binding.count as i64),
        ];
        slots.extend(
            binding
                .source
                .into_iter()
                .chain(binding.target)
                .map(KernelArg::I64),
        );
        // SAFETY: Both maps have the same nonempty logical domain and fit
        // their typed allocations. The guarded kernel writes each destination
        // once. Packed maps partition two aligned dense spans into complete
        // 16-byte groups. A partial write first retains the old allocation's contents.
        unsafe {
            stream.launch(cuda::KernelLaunch {
                sources: Default::default(),
                module,
                blocks: [blocks as u32, 1, 1],
                threads: [ViewMap::COPY_THREADS, 1, 1],
                shared_bytes: 0,
                inputs: &[input],
                outputs: std::slice::from_mut(&mut out),
                slots: &mut slots,
                tails: &tails,
            })
        }?;
        out.publish(spec, true)
    }
}
