use crate::diagnostic::Diagnostic;
use std::path::PathBuf;

#[derive(Default)]
pub struct Snapshots {
    dir: Option<PathBuf>,
    entry: usize,
}

impl Snapshots {
    pub fn new(entry: usize) -> Self {
        Self {
            dir: std::env::var_os("AIRR_TEST_IR_DIR").map(PathBuf::from),
            entry,
        }
    }

    pub(crate) fn write<T: AsRef<[u8]>>(
        &self,
        extension: &str,
        print: impl FnOnce() -> Result<T, Diagnostic>,
    ) -> Result<(), Diagnostic> {
        if let Some(dir) = &self.dir {
            std::fs::write(dir.join(format!("{}.{extension}", self.entry)), print()?)?;
        }
        Ok(())
    }
}
