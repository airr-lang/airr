//! Synchronous, immutable checkpoints for dense training state. Paths are
//! static AirR field paths. All sizes and offsets come from the caller's
//! template, never from untrusted checkpoint metadata.
use super::{Error, Tensor, rng};
use rustix::fs::{CWD, RenameFlags, renameat_with};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{Read, Write};
use std::ops::Range;
use std::path::Path;

fn failure(message: impl std::fmt::Display) -> Error {
    Error::Backend(format!("training checkpoint: {message}"))
}

/// One scalar or contiguous tensor field in the compiled record.
pub trait Field {
    fn layout(&self) -> (&'static str, usize, Option<&[i64]>);
    fn encode(&self, out: &mut Vec<u8>) -> Result<(), Error>;
    fn decode_like(&self, data: &[u8]) -> Result<Self, Error>
    where
        Self: Sized;
}

macro_rules! number {
    ($t:ty, $dtype:literal) => {
        impl Field for $t {
            fn layout(&self) -> (&'static str, usize, Option<&[i64]>) {
                ($dtype, size_of::<Self>(), None)
            }
            fn encode(&self, out: &mut Vec<u8>) -> Result<(), Error> {
                out.extend_from_slice(&self.to_le_bytes());
                Ok(())
            }
            fn decode_like(&self, data: &[u8]) -> Result<Self, Error> {
                Ok(Self::from_le_bytes(
                    data.try_into().map_err(|_| failure("wrong scalar size"))?,
                ))
            }
        }

        impl Field for Tensor<$t> {
            fn layout(&self) -> (&'static str, usize, Option<&[i64]>) {
                ($dtype, self.numel() * size_of::<$t>(), Some(self.shape()))
            }
            fn encode(&self, out: &mut Vec<u8>) -> Result<(), Error> {
                let host;
                let values = match self.device() {
                    super::Device::Cpu => self.host_slice()?,
                    _ => {
                        // This also observes pending work and propagates errors
                        // before a new checkpoint can become visible.
                        host = self.to_cpu()?;
                        host.host_slice()?
                    }
                };
                for value in values {
                    out.extend_from_slice(&value.to_le_bytes());
                }
                Ok(())
            }
            fn decode_like(&self, data: &[u8]) -> Result<Self, Error> {
                let mut values = self.spec().buffer()?;
                for bytes in data.chunks_exact(size_of::<$t>()) {
                    values.push(<$t>::from_le_bytes(bytes.try_into().unwrap()));
                }
                let tensor = self.spec().clone().bind(values)?;
                #[cfg(feature = "cuda-driver")]
                if let super::Device::Cuda(device) = self.device() {
                    return tensor.to_device(device as i32);
                }
                Ok(tensor)
            }
        }
    };
}

number!(f32, "F32");
number!(f64, "F64");
number!(i64, "I64");

type Fields<'a> = &'a [(&'a str, &'a dyn Field)];

// Other host features can enable serde_json's preserve_order. A checkpoint
// must have the same on-disk representation across those builds.
fn canonical(mut value: Value) -> Vec<u8> {
    value.sort_all_objects();
    value.to_string().into_bytes()
}

struct Layout {
    metadata: Vec<u8>,
    header: Vec<u8>,
    offsets: BTreeMap<String, Slot>,
    size: usize,
}

struct Slot {
    bytes: Range<usize>,
    dtype: &'static str,
    shape: Option<Vec<i64>>,
}

impl Layout {
    fn new(schema: &str, fields: Fields<'_>) -> Result<Self, Error> {
        let mut offsets = BTreeMap::new();
        let mut entries = BTreeMap::new();
        let mut scalars = Vec::new();
        let mut size = 0usize;
        for &(name, value) in fields {
            let (dtype, bytes, shape) = value.layout();
            let end = size.checked_add(bytes).ok_or(Error::Allocation)?;
            let slot = Slot {
                bytes: size..end,
                dtype,
                shape: shape.map(<[i64]>::to_vec),
            };
            if offsets.insert(name.to_owned(), slot).is_some() || name == "__metadata__" {
                return Err(failure(format!("invalid or duplicate field {name}")));
            }
            if shape.is_none() {
                scalars.push(name);
            }
            entries.insert(
                name,
                json!({"dtype":dtype,"shape":shape.unwrap_or_default(),"data_offsets":[size,end]}),
            );
            size = end;
        }
        let metadata =
            json!({"version":1,"schema":schema,"scalars":scalars,"rng":rng::REPLAY_VERSION});
        let mut header = canonical(json!(entries));
        header.resize(header.len().next_multiple_of(8), b' ');
        let mut prefix = (header.len() as u64).to_le_bytes().to_vec();
        prefix.extend(header);
        Ok(Self {
            metadata: canonical(metadata),
            header: prefix,
            offsets,
            size,
        })
    }

    fn validate_progress(&self, schema: &str, data: &[u8]) -> Result<(), Error> {
        let payload = data
            .get(self.header.len()..)
            .filter(|p| p.len() == self.size)
            .ok_or_else(|| failure("invalid payload size"))?;
        for path in schema
            .split('|')
            .filter_map(|s| s.strip_suffix("=std.rng.Replay"))
        {
            for name in ["step", "consumed"] {
                let key = if path.is_empty() {
                    name.to_string()
                } else {
                    format!("{path}.{name}")
                };
                let slot = self
                    .offsets
                    .get(&key)
                    .ok_or_else(|| failure(format!("missing {key}")))?;
                let value = i64::from_le_bytes(
                    payload[slot.bytes.clone()]
                        .try_into()
                        .map_err(|_| failure("invalid progress"))?,
                );
                if value < 0 {
                    return Err(failure(format!("negative {key}")));
                }
            }
        }
        Ok(())
    }
}

fn describe(data: &[u8]) -> Value {
    json!({"bytes":data.len(),"sha256":format!("{:x}", Sha256::digest(data))})
}

fn manifest(metadata: &[u8], tensors: &[u8]) -> Vec<u8> {
    canonical(
        json!({"version":1,"train.json":describe(metadata),"train.safetensors":describe(tensors)}),
    )
}

fn read_exact(path: &Path, len: usize) -> Result<Vec<u8>, Error> {
    let mut file = File::open(path).map_err(failure)?;
    if file.metadata().map_err(failure)?.len() != len as u64 {
        return Err(failure(format!("unexpected length for {}", path.display())));
    }
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(len)
        .map_err(|_| Error::Allocation)?;
    bytes.resize(len, 0);
    file.read_exact(&mut bytes).map_err(failure)?;
    Ok(bytes)
}

fn write_file(path: &Path, bytes: &[u8]) -> Result<(), Error> {
    let mut file = File::create_new(path).map_err(failure)?;
    file.write_all(bytes).map_err(failure)?;
    file.sync_all().map_err(failure)?;
    let mut check = File::open(path).map_err(failure)?;
    let mut digest = Sha256::new();
    std::io::copy(&mut check, &mut digest).map_err(failure)?;
    if digest.finalize() != Sha256::digest(bytes) {
        return Err(failure("staged file verification failed"));
    }
    Ok(())
}

pub fn save(path: &str, schema: &str, fields: Fields<'_>) -> Result<(), Error> {
    let layout = Layout::new(schema, fields)?;
    let mut data = layout.header.clone();
    data.try_reserve_exact(layout.size)
        .map_err(|_| Error::Allocation)?;
    for (_, value) in fields {
        value.encode(&mut data)?;
    }
    layout.validate_progress(schema, &data)?;
    let target = Path::new(path);
    let parent = target
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    std::fs::create_dir_all(parent).map_err(failure)?;
    let stage = tempfile::Builder::new()
        .prefix(".airr-step-")
        .tempdir_in(parent)
        .map_err(failure)?;
    write_file(&stage.path().join("train.safetensors"), &data)?;
    write_file(&stage.path().join("train.json"), &layout.metadata)?;
    write_file(
        &stage.path().join("manifest.json"),
        &manifest(&layout.metadata, &data),
    )?;
    let sync = |dir: &Path| File::open(dir).and_then(|f| f.sync_all()).map_err(failure);
    sync(stage.path())?;
    // A competing writer cannot replace an existing step, even an empty directory.
    renameat_with(CWD, stage.path(), CWD, target, RenameFlags::NOREPLACE).map_err(failure)?;
    let _ = stage.keep();
    sync(parent)
}

pub struct Snapshot {
    data: Vec<u8>,
    start: usize,
    offsets: BTreeMap<String, Slot>,
}

pub fn load(path: &str, schema: &str, fields: Fields<'_>) -> Result<Snapshot, Error> {
    let dir = Path::new(path);
    let layout = Layout::new(schema, fields)?;
    let meta = read_exact(&dir.join("train.json"), layout.metadata.len())?;
    if meta != layout.metadata {
        return Err(failure("incompatible schema or replay version"));
    }
    let start = layout.header.len();
    let data = read_exact(
        &dir.join("train.safetensors"),
        start.checked_add(layout.size).ok_or(Error::Allocation)?,
    )?;
    if !data.starts_with(&layout.header) {
        return Err(failure(
            "incompatible field names, dtypes, shapes or byte ranges",
        ));
    }
    let expected = manifest(&meta, &data);
    if read_exact(&dir.join("manifest.json"), expected.len())? != expected {
        return Err(failure("manifest or checksum mismatch"));
    }
    layout.validate_progress(schema, &data)?;
    Ok(Snapshot {
        data,
        start,
        offsets: layout.offsets,
    })
}

impl Snapshot {
    pub fn field<T: Field>(&self, name: &str, template: &T) -> Result<T, Error> {
        let slot = self
            .offsets
            .get(name)
            .ok_or_else(|| failure(format!("missing field {name}")))?;
        let (dtype, size, shape) = template.layout();
        if slot.dtype != dtype || slot.bytes.len() != size || slot.shape.as_deref() != shape {
            return Err(failure(format!("invalid template for {name}")));
        }
        template.decode_like(&self.data[self.start..][slot.bytes.clone()])
    }
}
