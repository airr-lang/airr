//! An export must keep its spelling in both the generated header and definition.
use super::{Checked, HashSet, adapter};

// Keep generated temporaries, guard lambdas, C buffer parameters and helper
// names out of the set of possible user spellings. A single function may
// contain several inlined definitions of the same AirR binding.
pub(super) fn local(name: &str) -> bool {
    let prefix = name.trim_end_matches(|c: char| c.is_ascii_digit());
    if prefix != name
        && matches!(
            prefix,
            "v" | "next"
                | "entry"
                | "arg"
                | "index"
                | "end"
                | "slot"
                | "items"
                | "updated"
                | "text"
                | "changed"
                | "slice"
        )
    {
        return false;
    }
    if name.strip_prefix('v').is_some_and(|s| {
        s.trim_start_matches(|c: char| c.is_ascii_digit())
            .starts_with('_')
    }) {
        return false;
    }
    !matches!(name, "std" | "out" | "block" | "reason" | "first") && check(name).is_ok()
}

pub(super) fn locals(program: &Checked, debug: bool) -> Vec<String> {
    let mut used = HashSet::new();
    program
        .steps
        .iter()
        .enumerate()
        .map(|(i, step)| {
            if debug
                && let Some(name) = step.binding_name.as_deref()
                && local(name)
                && used.insert(name)
            {
                name.to_owned()
            } else {
                format!("v{i}")
            }
        })
        .collect()
}

const KEYWORDS: &str = "
    alignas alignof and and_eq asm auto bitand bitor bool break case catch char
    char8_t char16_t char32_t class compl concept const consteval constexpr
    constinit const_cast continue co_await co_return co_yield decltype default
    delete do double dynamic_cast else enum explicit export extern false float
    for friend goto if inline int long main mutable namespace new noexcept not
    not_eq nullptr operator or or_eq private protected public register
    reinterpret_cast requires restrict return short signed sizeof static
    static_assert static_cast std struct switch template this thread_local
    throw true try typedef typeid typename typeof typeof_unqual union unsigned
    using virtual void volatile wchar_t while xor xor_eq
";

// Names exposed by the standard headers used in generated units. Include
// function-like macros too: the parameter list triggers their expansion.
const STANDARD: &str = "
    NULL EOF FILE fpos_t stdin stdout stderr BUFSIZ FOPEN_MAX FILENAME_MAX
    L_tmpnam SEEK_CUR SEEK_END SEEK_SET TMP_MAX assert errno va_list size_t
    ptrdiff_t max_align_t time_t clock_t wchar_t wint_t sig_atomic_t
    SIZE_MAX PTRDIFF_MIN PTRDIFF_MAX SIG_ATOMIC_MIN SIG_ATOMIC_MAX
    WCHAR_MIN WCHAR_MAX WINT_MIN WINT_MAX CHAR_BIT CHAR_MIN CHAR_MAX
    SCHAR_MIN SCHAR_MAX UCHAR_MAX SHRT_MIN SHRT_MAX USHRT_MAX INT_MIN
    INT_MAX UINT_MAX LONG_MIN LONG_MAX ULONG_MAX LLONG_MIN LLONG_MAX
    ULLONG_MAX MB_LEN_MAX MB_CUR_MAX EXIT_SUCCESS EXIT_FAILURE RAND_MAX
    NAN INFINITY HUGE_VAL HUGE_VALF HUGE_VALL FP_NAN FP_INFINITE FP_ZERO
    FP_SUBNORMAL FP_NORMAL FP_ILOGB0 FP_ILOGBNAN MATH_ERRNO MATH_ERREXCEPT
    math_errhandling M_E M_LOG2E M_LOG10E M_LN2 M_LN10 M_PI M_PI_2 M_PI_4
    M_1_PI M_2_PI M_2_SQRTPI M_SQRT2 M_SQRT1_2
    printf fprintf sprintf snprintf puts fputs putchar fopen fclose
    malloc calloc realloc free memcpy memmove memset strlen strcmp
    abort exit abs sqrt trunc isnan isfinite
";

const INTERNAL: &str = "
    airr AIRR_CPP_ERROR_V1 AirrCase AirrResult AirrDeque AirrPriorityQueue
    airr_parse_i64 airr_add_overflows airr_sub_overflows airr_mul_overflows
    airr_guard_add airr_guard_sub airr_guard_mul airr_guard_div airr_guard_read
    airr_get airr_remove airr_copy_input airr_utf8_count AIRR_CPP_FUTURE_V1
";

fn stdint(name: &str) -> bool {
    if matches!(name, "intptr_t" | "uintptr_t" | "intmax_t" | "uintmax_t") {
        return true;
    }
    let width = |s: &str| matches!(s, "8" | "16" | "32" | "64");
    if let Some(ty) = name
        .strip_prefix('u')
        .unwrap_or(name)
        .strip_prefix("int")
        .and_then(|s| s.strip_suffix("_t"))
    {
        return width(
            ty.strip_prefix("_least")
                .or_else(|| ty.strip_prefix("_fast"))
                .unwrap_or(ty),
        );
    }
    let Some(rest) = name.strip_prefix('U').unwrap_or(name).strip_prefix("INT") else {
        return false;
    };
    let Some((kind, suffix)) = rest.rsplit_once('_') else {
        return false;
    };
    matches!(suffix, "MIN" | "MAX" | "C" | "WIDTH")
        && (matches!(kind, "MAX" | "PTR")
            || width(
                kind.strip_prefix("_LEAST")
                    .or_else(|| kind.strip_prefix("_FAST"))
                    .unwrap_or(kind),
            ))
}

pub(super) fn check(name: &str) -> Result<(), String> {
    if name.starts_with('_')
        || name.contains("__")
        || name.starts_with("airr_frame_")
        || name.starts_with("airr_async_")
        || stdint(name)
        || [KEYWORDS, STANDARD, INTERNAL]
            .iter()
            .any(|set| set.split_ascii_whitespace().any(|word| word == name))
    {
        return Err(format!(
            "{name} is reserved in C, C++ or the generated implementation"
        ));
    }
    adapter::check_name(name)
}
