//! Per-thread, per-primary-context storage. Count allocations, never aliases.
//! Idle blocks have no event, stream or external owner. Only the last owner
//! of an allocation, after checking completion, may offer a block for reuse.
use super::{Address, CudaStream, Device, Error};
#[cfg(feature = "tensor-ir")]
use std::rc::Rc;

/// All sizes are bytes. CUDA's device-wide snapshot is separate from the
/// allocations tracked by this AirR host thread. Mapped host memory is
/// counted once, even when both CPU and GPU can address it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CudaMemoryInfo {
    pub free: usize,
    pub total: usize,
    pub device: usize,
    pub mapped: usize,
    pub workspace: usize,
    pub peak_device: usize,
    pub peak_mapped: usize,
    pub peak_workspace: usize,
    pub peak_live: usize,
    pub peak_reserved: usize,
    pub cached: usize,
    pub pool_limit: usize,
    pub allocations: u64,
    pub reuses: u64,
    pub requested: u64,
    pub upload: u64,
    pub download: u64,
    pub copy: u64,
}

impl CudaMemoryInfo {
    pub fn live(&self) -> usize {
        self.device + self.mapped + self.workspace
    }

    fn update_peak(&mut self) {
        self.peak_device = self.peak_device.max(self.device);
        self.peak_mapped = self.peak_mapped.max(self.mapped);
        self.peak_workspace = self.peak_workspace.max(self.workspace);
        self.peak_live = self.peak_live.max(self.live());
        self.peak_reserved = self.peak_reserved.max(self.live() + self.cached);
    }
}

impl std::fmt::Display for CudaMemoryInfo {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            out,
            "free={} total={} device={} mapped={} workspace={} live={} peak_device={} peak_mapped={} peak_workspace={} peak_live={} peak_reserved={} cached={} pool_limit={} allocations={} reuses={} requested={} upload={} download={} copy={}",
            self.free,
            self.total,
            self.device,
            self.mapped,
            self.workspace,
            self.live(),
            self.peak_device,
            self.peak_mapped,
            self.peak_workspace,
            self.peak_live,
            self.peak_reserved,
            self.cached,
            self.pool_limit,
            self.allocations,
            self.reuses,
            self.requested,
            self.upload,
            self.download,
            self.copy
        )
    }
}

// A host mapping and its device alias have one owner. Never hand a mapped
// address to cuMemFree, or substitute one for an ordinary device allocation.
#[derive(Debug, PartialEq, Eq)]
enum Block {
    Device(Address),
    #[cfg(any(feature = "simt", feature = "tensor-ir"))]
    Mapped(Address, super::Handle),
}

#[derive(Default)]
pub(super) struct Memory {
    pub info: CudaMemoryInfo,
    idle: Vec<(usize, Block)>,
}

impl Memory {
    pub fn configured() -> Result<Self, Error> {
        let mut memory = Self::default();
        if let Some(value) = std::env::var_os("AIRR_CUDA_POOL_BYTES") {
            memory.info.pool_limit =
                value.to_str().and_then(|v| v.parse().ok()).ok_or_else(|| {
                    Error::Backend("AIRR_CUDA_POOL_BYTES requires a nonnegative byte count".into())
                })?;
        }
        Ok(memory)
    }

    fn take(&mut self, bytes: usize, mapped: bool) -> Option<Block> {
        let index = self.idle.iter().rposition(|(size, block)| {
            *size == bytes && matches!(block, Block::Device(_)) != mapped
        })?;
        self.info.cached -= bytes;
        Some(self.idle.swap_remove(index).1)
    }

    fn acquire(&mut self, bytes: usize, reused: bool) {
        self.info.device += bytes;
        self.record(bytes, reused);
    }

    fn record(&mut self, bytes: usize, reused: bool) {
        let info = &mut self.info;
        if reused {
            info.reuses = info.reuses.saturating_add(1);
        } else {
            info.allocations = info.allocations.saturating_add(1);
        }
        info.requested = info.requested.saturating_add(bytes as u64);
        info.update_peak();
    }

    fn retire(&mut self, bytes: usize, block: Block, complete: bool) -> bool {
        match block {
            Block::Device(_) => self.info.device -= bytes,
            #[cfg(any(feature = "simt", feature = "tensor-ir"))]
            Block::Mapped(..) => self.info.mapped -= bytes,
        }
        // A byte budget alone would permit an unbounded number of tiny
        // allocations. Bound the metadata and the lookup cost as well.
        if complete && self.idle.len() < 256 && bytes <= self.info.pool_limit - self.info.cached {
            self.info.cached += bytes;
            self.idle.push((bytes, block));
            return true;
        }
        false
    }

    #[cfg(any(feature = "tensor-ir", feature = "simt"))]
    pub fn mapped(&mut self, bytes: usize, pooled: bool) {
        self.info.mapped += bytes;
        if pooled {
            self.record(bytes, false);
        } else {
            self.info.update_peak();
        }
    }

    #[cfg(feature = "simt")]
    pub fn take_mapping(&mut self, bytes: usize) -> Option<(Address, super::Handle)> {
        match self.take(bytes, true)? {
            Block::Mapped(address, host) => {
                self.info.mapped += bytes;
                self.record(bytes, true);
                Some((address, host))
            }
            Block::Device(_) => unreachable!(),
        }
    }

    #[cfg(any(feature = "simt", feature = "tensor-ir"))]
    pub fn retire_mapping(
        &mut self,
        bytes: usize,
        address: Address,
        host: super::Handle,
        complete: bool,
    ) -> bool {
        self.retire(bytes, Block::Mapped(address, host), complete)
    }
}

impl Device {
    pub(super) fn acquire(&self, bytes: usize) -> Result<Address, Error> {
        if bytes == 0 {
            return Ok(0);
        }
        let cached = if self.saw_failure.get() {
            None
        } else {
            self.memory.borrow_mut().take(bytes, false)
        };
        let address = match cached {
            Some(Block::Device(address)) => address,
            #[cfg(any(feature = "simt", feature = "tensor-ir"))]
            Some(Block::Mapped(..)) => unreachable!(),
            None => {
                let mut address = 0;
                // SAFETY: The caller installed this device's primary context.
                // The driver receives a live CUdeviceptr output slot.
                self.driver.check("cuMemAlloc", unsafe {
                    (self.driver.alloc)(&mut address, bytes)
                })?;
                address
            }
        };
        self.memory.borrow_mut().acquire(bytes, cached.is_some());
        Ok(address)
    }

    pub(super) fn recycle(&self, bytes: usize, address: Address, complete: bool) {
        if !self.memory.borrow_mut().retire(
            bytes,
            Block::Device(address),
            complete && !self.saw_failure.get(),
        ) {
            // SAFETY: Called only on destruction of an owned device allocation
            // with its context current. The pool did not accept the address.
            unsafe {
                (self.driver.free)(address);
            }
        }
    }

    pub(super) fn trim_current(&self, limit: usize) -> Result<(), Error> {
        let mut memory = self.memory.borrow_mut();
        while memory.info.cached > limit {
            // A driver error may refer to an earlier asynchronous operation.
            // Never hand the address out again after attempting the free.
            let (bytes, block) = memory.idle.pop().expect("nonempty CUDA pool");
            memory.info.cached -= bytes;
            // SAFETY: Only idle, uniquely owned allocations from this context
            // enter this list. The current context is installed by the caller.
            let (op, status) = unsafe {
                match block {
                    Block::Device(address) => ("cuMemFree(pool)", (self.driver.free)(address)),
                    #[cfg(any(feature = "simt", feature = "tensor-ir"))]
                    Block::Mapped(_, host) => {
                        ("cuMemFreeHost(pool)", (self.driver.host_free)(host))
                    }
                }
            };
            self.driver.check(op, status)?;
        }
        Ok(())
    }
}

impl CudaStream {
    /// Snapshot all streams on this thread sharing the selected device.
    pub fn memory_info(&self) -> Result<CudaMemoryInfo, Error> {
        let device = &self.get()?.device;
        let _current = device.enter()?;
        let mut info = device.memory.borrow().info;
        // SAFETY: Both size_t slots are live in the selected CUDA context.
        device.driver.check("cuMemGetInfo", unsafe {
            (device.driver.memory_info)(&mut info.free, &mut info.total)
        })?;
        Ok(info)
    }

    /// Cap idle device and mapped storage together. Zero drains and disables the pool.
    /// This does not invalidate tensors or change any other context.
    pub fn set_pool_limit(&self, bytes: usize) -> Result<(), Error> {
        let device = &self.get()?.device;
        let _current = device.enter()?;
        device.trim_current(bytes)?;
        device.memory.borrow_mut().info.pool_limit = bytes;
        Ok(())
    }
}

/// TensorIR's launch storage belongs to the host. Retain the charge together
/// with its storage until the submission event releases both.
#[cfg(feature = "tensor-ir")]
pub(in crate::tensor) struct LaunchStorage {
    device: Rc<Device>,
    pub words: Vec<u64>,
}

#[cfg(feature = "tensor-ir")]
impl LaunchStorage {
    pub fn new(device: &Rc<Device>, words: usize) -> Result<Self, Error> {
        let mut storage = Vec::new();
        storage
            .try_reserve_exact(words)
            .map_err(|_| Error::Allocation)?;
        storage.resize(words, 0);
        let info = &mut device.memory.borrow_mut().info;
        info.workspace += storage.capacity() * size_of::<u64>();
        info.update_peak();
        Ok(Self {
            device: device.clone(),
            words: storage,
        })
    }
}

#[cfg(feature = "tensor-ir")]
impl Drop for LaunchStorage {
    fn drop(&mut self) {
        self.device.memory.borrow_mut().info.workspace -= self.words.capacity() * size_of::<u64>();
    }
}
