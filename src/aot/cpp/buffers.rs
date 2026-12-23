//! Borrow C inputs only long enough to make an owned snapshot. Validate all
//! pointer/length pairs before reading any of them or evaluating user code.
use super::*;

pub(super) const HEADER: &str = r#"#include <stddef.h>
/* Read-only inputs must remain readable and unchanged through the call.
   Array lengths count elements. String lengths count UTF-8 bytes, including
   embedded NULs, without a terminator. A null input requires zero length.
   Invalid UTF-8 returns -2. No pointer is retained. */
"#;

// The SDK cannot prove the extent of foreign allocations. Limit its FFI
// exemption to the range constructor, never to the generated function.
const COPY: &str = r#"// The C caller supplies count readable, properly aligned elements.
// All pointer and length checks precede this copy. No address escapes.
template<class R, class T>
#ifdef __SAFE_CXX__
__unsafe
#endif
static R airr_copy_input(const T* data, size_t count) {
    if (!count) return {};
    return R(data, data + count);
}"#;

// Count Unicode scalar values. Bound the first continuation separately
// to reject overlong encodings, surrogates and values above U+10FFFF.
pub(super) const UTF8: &str = r#"static int64_t airr_utf8_count(const std::string& text) {
    int64_t count = 0;
    int remaining = 0;
    unsigned low = 0x80, high = 0xbf;
    for (unsigned char c : text) {
        if (remaining) {
            if (c < low || c > high) return -1;
            low = 0x80;
            high = 0xbf;
            --remaining;
            continue;
        }
        ++count;
        if (c < 0x80) continue;
        if (c < 0xc2 || c > 0xf4) return -1;
        remaining = c < 0xe0 ? 1 : (c < 0xf0 ? 2 : 3);
        if (c == 0xe0) low = 0xa0;
        if (c == 0xed) high = 0x9f;
        if (c == 0xf0) low = 0x90;
        if (c == 0xf4) high = 0x8f;
    }
    return remaining ? -1 : count;
}"#;

#[derive(Default)]
pub(super) struct Inputs {
    pub checks: String,
    pub copies: String,
}

impl Inputs {
    pub fn add(
        &mut self,
        emitter: &mut Emitter,
        ty: &Ty,
        id: usize,
        local: &str,
    ) -> Result<&'static str, String> {
        let element = match ty {
            Ty::String => "char",
            Ty::Vector(e) => match e.ty() {
                Ty::U8 => "uint8_t",
                Ty::Usize => "uint64_t",
                t => abi_type(&t)?,
            },
            _ => {
                return Err(format!(
                    "AbiError  C reference parameters require ref Vec<scalar> or ref String, found {ty:?}"
                ));
            }
        };
        let data = format!("v{id}_data");
        let target = emitter.ty(ty)?;
        emitter.helpers.insert(COPY);
        writeln!(self.checks, "    if ((!{data} && {data}_len) || {data}_len > PTRDIFF_MAX / sizeof({element})) return -1;").unwrap();
        writeln!(
            self.copies,
            "    auto {local} = airr_copy_input<{target}>({data}, {data}_len);"
        )
        .unwrap();
        if *ty == Ty::String {
            emitter.helpers.insert(UTF8);
            writeln!(
                self.copies,
                "    const auto v{id}_chars = airr_utf8_count({local});\n    if (v{id}_chars < 0) return -2;"
            )
            .unwrap();
        }
        Ok(element)
    }
}
