use flate2::{
    Compression,
    read::{MultiGzDecoder, ZlibDecoder},
    write::{GzEncoder, ZlibEncoder},
};
use std::io::{Read, Write};

pub(crate) fn level(n: i64) -> Result<Compression, String> {
    match n {
        -1 => Ok(Compression::default()),
        0..=9 => Ok(Compression::new(n as u32)),
        _ => Err("compression level must be -1 or 0..9".into()),
    }
}
pub fn compress(data: &[u8], n: i64, gzip: bool) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    if gzip {
        let mut writer = GzEncoder::new(&mut out, level(n)?);
        writer
            .write_all(data)
            .and_then(|_| writer.finish())
            .map_err(|e| e.to_string())?;
    } else {
        let mut writer = ZlibEncoder::new(&mut out, level(n)?);
        writer
            .write_all(data)
            .and_then(|_| writer.finish())
            .map_err(|e| e.to_string())?;
    }
    Ok(out)
}
pub fn decompress(data: &[u8], gzip: bool) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    if gzip {
        MultiGzDecoder::new(data)
            .read_to_end(&mut out)
            .map_err(|e| e.to_string())?;
    } else {
        let mut reader = ZlibDecoder::new(data);
        reader.read_to_end(&mut out).map_err(|e| e.to_string())?;
        let n = reader.total_in() as usize;
        if n < 6 || data.get(n - 4..n) != Some(&adler2::adler32_slice(&out).to_be_bytes()) {
            return Err("invalid or truncated zlib stream".into());
        }
    }
    Ok(out)
}
pub fn crc32(data: &[u8], value: i64) -> i64 {
    let mut h = crc32fast::Hasher::new_with_initial(value as u32);
    h.update(data);
    h.finalize() as i64
}
pub fn adler32(data: &[u8], value: i64) -> i64 {
    let mut h = adler2::Adler32::from_checksum(value as u32);
    h.write_slice(data);
    h.checksum() as i64
}

pub fn hexlify(data: &[u8]) -> Vec<u8> {
    let hex = b"0123456789abcdef";
    data.iter()
        .flat_map(|x| [hex[(x >> 4) as usize], hex[(x & 15) as usize]])
        .collect()
}
pub fn unhexlify(data: &[u8]) -> Result<Vec<u8>, String> {
    let (pairs, tail) = data.as_chunks::<2>();
    if !tail.is_empty() {
        return Err("odd-length string".into());
    }
    let digit = |c: u8| (c as char).to_digit(16).ok_or("non-hexadecimal digit");
    pairs.iter()
        .map(|p| Ok((digit(p[0])? * 16 + digit(p[1])?) as u8))
        .collect()
}
