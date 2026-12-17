// The command-line ABI accepts strtod syntax and prints %.17g.
use std::ffi::{CString, OsStr, c_char, c_int};

#[cfg_attr(target_env = "msvc", link(name = "legacy_stdio_definitions"))]
unsafe extern "C" {
    #[cfg_attr(target_os = "linux", link_name = "__errno_location")]
    #[cfg_attr(target_os = "macos", link_name = "__error")]
    #[cfg_attr(windows, link_name = "_errno")]
    fn errno_location() -> *mut c_int;
    fn strtoll(s: *const c_char, end: *mut *mut c_char, base: c_int) -> i64;
    fn strtod(s: *const c_char, end: *mut *mut c_char) -> f64;
    fn printf(format: *const c_char, ...) -> c_int;
}

fn parse<T>(arg: &OsStr, convert: impl FnOnce(*const c_char, *mut *mut c_char) -> T) -> Option<T> {
    let text = CString::new(arg.as_encoded_bytes()).ok()?;
    let mut end = std::ptr::null_mut();
    // SAFETY: libc provides a valid thread-local errno slot. The conversion
    // receives a live C string and writes its end pointer into our local slot.
    unsafe {
        let errno = errno_location();
        *errno = 0;
        let result = convert(text.as_ptr(), &mut end);
        (*errno == 0 && end != text.as_ptr().cast_mut() && *end == 0).then_some(result)
    }
}

pub fn args_os() -> impl Iterator<Item = std::ffi::OsString> {
    let mut args = std::env::args_os();
    let first = args.next();
    #[cfg(windows)]
    let first = std::env::var_os("AIRR_SCRIPT_ARG0").or(first);
    first.into_iter().chain(args)
}

pub fn int(arg: &OsStr) -> Option<i64> {
    // SAFETY: parse supplies a terminated input and a valid end pointer.
    parse(arg, |s, end| unsafe { strtoll(s, end, 10) })
}

pub fn float(arg: &OsStr) -> Option<f64> {
    // SAFETY: parse supplies a terminated input and a valid end pointer.
    parse(arg, |s, end| unsafe { strtod(s, end) })
}

pub fn print_float(value: f64) {
    // SAFETY: the constant format consumes one C double, passed as f64.
    unsafe { printf(c"%.17g\n".as_ptr(), value) };
}
