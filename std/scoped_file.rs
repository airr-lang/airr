//! File handles may be lent to scoped workers. All reads through the same
//! handle share both the kernel offset and the reader's buffered bytes.
use std::{
    fs::File,
    io::{self, BufRead, BufReader, Write},
    sync::{Arc, Mutex},
};

#[derive(Clone, Default)]
pub struct FileHandle(Arc<Mutex<Option<BufReader<File>>>>);

impl FileHandle {
    fn with<T>(&self, f: impl FnOnce(&mut BufReader<File>) -> io::Result<T>) -> io::Result<T> {
        let mut slot = self
            .0
            .lock()
            .map_err(|_| io::Error::other("file lock poisoned"))?;
        f(slot
            .as_mut()
            .ok_or_else(|| io::Error::other("closed file"))?)
    }
    fn close(&self) {
        self.0.lock().unwrap_or_else(|e| e.into_inner()).take();
    }
    pub fn read_line(&self) -> io::Result<String> {
        self.with(|r| {
            let mut s = String::new();
            r.read_line(&mut s)?;
            Ok(s)
        })
    }
    pub fn read_chunk(&self, n: usize) -> io::Result<Vec<u8>> {
        self.with(|r| super::read_chunk(r, n))
    }
    pub fn write(&self, data: &[u8]) -> io::Result<usize> {
        self.with(|r| r.get_mut().write(data))
    }
    pub fn write_all(&self, data: &[u8]) -> io::Result<()> {
        self.with(|r| r.get_mut().write_all(data))
    }
    pub fn flush(&self) -> io::Result<()> {
        self.with(|r| r.get_mut().flush())
    }
}

#[derive(Default)]
pub struct Files {
    slots: Vec<(usize, bool, FileHandle)>,
}
impl Files {
    pub fn open(&mut self, path: &str, create: bool, scope: usize) -> io::Result<FileHandle> {
        let file = if create {
            File::create(path)
        } else {
            File::open(path)
        }
        .map_err(|e| io::Error::new(e.kind(), format!("{path}: {e}")))?;
        let handle = FileHandle(Arc::new(Mutex::new(Some(BufReader::new(file)))));
        self.slots.push((scope, true, handle.clone()));
        Ok(handle)
    }
    pub fn bind(&mut self, handle: &FileHandle, scope: usize, transferring: bool) {
        if let Some((owner, temporary, _)) = self
            .slots
            .iter_mut()
            .find(|(_, _, f)| Arc::ptr_eq(&f.0, &handle.0))
            && (transferring || *temporary)
        {
            *owner = scope;
            *temporary = transferring;
        }
    }
    pub fn release(&mut self, handle: &FileHandle) {
        self.slots.retain(|(_, _, f)| !Arc::ptr_eq(&f.0, &handle.0));
        handle.close();
    }
    pub fn leave(&mut self, scope: usize, parent: usize, keep: &[FileHandle]) {
        self.slots.retain_mut(|(owner, _, file)| {
            if *owner != scope {
                return true;
            }
            if keep.iter().any(|f| Arc::ptr_eq(&f.0, &file.0)) {
                *owner = parent;
                return true;
            }
            file.close();
            false
        });
    }
}
