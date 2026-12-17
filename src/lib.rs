#![feature(f128, formatting_options)]
#![cfg_attr(feature = "compiler", allow(internal_features))]
#![cfg_attr(
    feature = "compiler",
    feature(
        cfg_c_types,
        cfg_target_has_atomic,
        cfg_target_has_threads,
        cfg_target_object_format,
        cfg_target_thread_local,
        cfg_target_has_reliable_f16_f128
    )
)]
#![cfg_attr(
    all(feature = "compiler", target_arch = "aarch64"),
    feature(cfg_target_has_reliable_f16b)
)]

pub mod diagnostic;
pub use airr_host_std as host_std;
pub mod runtime;
pub mod value;

// The seed and project-specific entry points link the same compiler.
#[cfg(feature = "compiler")]
extern crate self as airr_native;
#[cfg(feature = "compiler")]
include!("driver.rs");
