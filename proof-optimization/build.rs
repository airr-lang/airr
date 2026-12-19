fn main() {
    #[cfg(feature = "clarabel-sdp")]
    // GNU ld uses --as-needed. Place the library after the Rust archives
    // that reference the BLAS and LAPACK symbols.
    println!("cargo:rustc-link-arg=-lopenblas");
}
