//! Incremental SHA-2. Reading a digest finalizes a snapshot, not the live state.
use sha2::{Digest, Sha256, Sha512};
use std::io::Read;

#[derive(Clone)]
pub enum State {
    Sha256(Sha256),
    Sha512(Sha512),
}

impl std::fmt::Debug for State {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Sha256(_) => "sha256",
            Self::Sha512(_) => "sha512",
        })
    }
}

impl State {
    pub fn new(data: &[u8], wide: bool) -> Self {
        if wide {
            Self::Sha512(Sha512::new_with_prefix(data))
        } else {
            Self::Sha256(Sha256::new_with_prefix(data))
        }
    }

    fn extend(&mut self, data: &[u8]) {
        match self {
            Self::Sha256(s) => s.update(data),
            Self::Sha512(s) => s.update(data),
        }
    }

    pub fn updated(&self, data: &[u8]) -> Self {
        let mut next = self.clone();
        next.extend(data);
        next
    }

    pub fn digest(&self) -> Vec<u8> {
        match self {
            Self::Sha256(s) => s.clone().finalize().to_vec(),
            Self::Sha512(s) => s.clone().finalize().to_vec(),
        }
    }

    pub fn hexdigest(&self) -> String {
        match self {
            Self::Sha256(s) => format!("{:x}", s.clone().finalize()),
            Self::Sha512(s) => format!("{:x}", s.clone().finalize()),
        }
    }
}

pub fn file_digest(path: &str, digest: &str) -> Result<State, String> {
    let mut state = match digest {
        "sha256" => State::new(&[], false),
        "sha512" => State::new(&[], true),
        _ => return Err(format!("expected sha256 or sha512, got {digest:?}")),
    };
    let error = |e: std::io::Error| format!("{path}: {e}");
    let mut file = std::fs::File::open(path).map_err(error)?;
    let mut buffer = vec![0; 256 * 1024];
    loop {
        match file.read(&mut buffer) {
            Ok(0) => return Ok(state),
            Ok(n) => state.extend(&buffer[..n]),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(error(e)),
        }
    }
}
