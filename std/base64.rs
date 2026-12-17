//! Byte-preserving Base64 codecs for std.python.base64.
use ::base64::{
    Engine, alphabet,
    engine::{DecodePaddingMode, GeneralPurpose, GeneralPurposeConfig},
};

fn codec(url: bool, padded: bool) -> GeneralPurpose {
    let alphabet = if url {
        &alphabet::URL_SAFE
    } else {
        &alphabet::STANDARD
    };
    let padding = if padded {
        DecodePaddingMode::RequireCanonical
    } else {
        DecodePaddingMode::Indifferent
    };
    let config = GeneralPurposeConfig::new()
        .with_encode_padding(padded)
        .with_decode_padding_mode(padding)
        .with_decode_allow_trailing_bits(true);
    GeneralPurpose::new(alphabet, config)
}

pub fn encode(data: &[u8], url: bool, padded: bool) -> Vec<u8> {
    codec(url, padded).encode(data).into_bytes()
}

pub fn decode(data: &[u8], url: bool, padded: bool, validate: bool) -> Result<Vec<u8>, String> {
    let cleaned;
    let input = if validate {
        data
    } else {
        // Ignore non-alphabet bytes before checking padding. The URL-safe
        // decoder also accepts standard '+' and '/' like CPython.
        cleaned = data
            .iter()
            .filter_map(|&b| match b {
                b'+' if url => Some(b'-'),
                b'/' if url => Some(b'_'),
                b'-' | b'_' if url => Some(b),
                b'+' | b'/' | b'=' => Some(b),
                c if c.is_ascii_alphanumeric() => Some(c),
                _ => None,
            })
            .collect::<Vec<_>>();
        &cleaned
    };
    codec(url, padded)
        .decode(input)
        .map_err(|e| format!("invalid Base64: {e}"))
}
