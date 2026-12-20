#![cfg_attr(not(target_family = "wasm"), feature(f128))]
#![feature(formatting_options)]
#![cfg_attr(feature = "frontend", allow(internal_features))]
#![cfg_attr(
    feature = "frontend",
    feature(
        cfg_c_types,
        cfg_target_has_atomic,
        cfg_target_has_threads,
        cfg_target_object_format,
        cfg_target_thread_local,
        cfg_target_has_reliable_f16_f128,
        cfg_target_has_reliable_f16b
    )
)]

pub mod diagnostic;
pub use airr_host_std as host_std;
#[cfg(not(target_family = "wasm"))]
pub mod runtime;
pub mod value;

#[cfg(feature = "frontend")]
extern crate self as airr_native;
#[cfg(feature = "frontend")]
mod aot;
#[cfg(feature = "frontend")]
mod cfg;
#[cfg(feature = "frontend")]
mod check;
#[cfg(feature = "frontend")]
pub mod frontend;
#[cfg(feature = "frontend")]
mod modules;
#[cfg(feature = "frontend")]
mod parser;
#[cfg(feature = "frontend")]
mod report;
#[cfg(feature = "frontend")]
mod rewrites;
#[cfg(feature = "frontend")]
mod rust_crates;
#[cfg(feature = "frontend")]
mod storage;
#[cfg(feature = "ts")]
pub mod ts;

// Only the native compiler can grow the stack across recursive parser/checker calls.
#[cfg(feature = "frontend")]
fn with_stack<T>(f: impl FnOnce() -> T) -> T {
    #[cfg(feature = "compiler")]
    return stacker::maybe_grow(512 * 1024, 4 * 1024 * 1024, f);
    #[cfg(not(feature = "compiler"))]
    f()
}

#[cfg(all(feature = "wasm", target_arch = "wasm32", target_os = "unknown"))]
mod wasm;

// The seed and project-specific entry points link the same compiler.
#[cfg(feature = "compiler")]
include!("driver.rs");
