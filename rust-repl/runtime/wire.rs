//! Shared by the embedding application and the session toolchain. Only bytes
//! cross the process boundary. Never send a Rust object layout or pointer.
use std::io::{self, ErrorKind, Read, Write};

pub const MAX_BYTES: usize = 16 * 1024 * 1024;
pub const OK: u32 = 0;
pub const REJECT: u32 = 1;
pub const PANIC: u32 = 2;

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(ErrorKind::InvalidData, message)
}

pub fn send(mut stream: impl Write, code: u32, bytes: &[u8]) -> io::Result<()> {
    if bytes.len() > MAX_BYTES {
        return Err(invalid("message exceeds byte limit"));
    }
    let mut header = [0; 8];
    header[..4].copy_from_slice(&code.to_le_bytes());
    header[4..].copy_from_slice(&(bytes.len() as u32).to_le_bytes());
    stream.write_all(&header)?;
    stream.write_all(bytes)
}

pub fn receive(mut stream: impl Read, bytes: &mut Vec<u8>) -> io::Result<u32> {
    let mut header = [0; 8];
    stream.read_exact(&mut header)?;
    let len = u32::from_le_bytes(header[4..].try_into().unwrap()) as usize;
    if len > MAX_BYTES {
        return Err(invalid("message exceeds byte limit"));
    }
    bytes.resize(len, 0);
    stream.read_exact(bytes)?;
    Ok(u32::from_le_bytes(header[..4].try_into().unwrap()))
}

/// Owned arguments and results for a compiled function. Both peers must
/// agree on the complete input and output types before invoking user code.
pub trait Wire: Sized {
    #[doc(hidden)]
    fn schema(out: &mut Vec<u8>);
    #[doc(hidden)]
    fn encode(&self, out: &mut Vec<u8>) -> io::Result<()>;
    #[doc(hidden)]
    fn decode(bytes: &mut &[u8]) -> io::Result<Self>;
}

fn put(out: &mut Vec<u8>, bytes: &[u8]) -> io::Result<()> {
    if bytes.len() > MAX_BYTES.saturating_sub(out.len()) {
        return Err(invalid("message exceeds byte limit"));
    }
    out.extend_from_slice(bytes);
    Ok(())
}

fn take<'a>(input: &mut &'a [u8], n: usize) -> io::Result<&'a [u8]> {
    let (value, rest) = input
        .split_at_checked(n)
        .ok_or_else(|| invalid("truncated value"))?;
    *input = rest;
    Ok(value)
}

macro_rules! numbers {
    ($($tag:literal => $ty:ty),*) => {$(
        impl Wire for $ty {
            fn schema(out: &mut Vec<u8>) { out.push($tag); }
            fn encode(&self, out: &mut Vec<u8>) -> io::Result<()> {
                put(out, &self.to_le_bytes())
            }
            fn decode(input: &mut &[u8]) -> io::Result<Self> {
                Ok(Self::from_le_bytes(take(input, size_of::<Self>())?.try_into().unwrap()))
            }
        }
    )*};
}

numbers!(1 => u8, 2 => u16, 3 => u32, 4 => u64, 5 => u128, 6 => usize,
         7 => i8, 8 => i16, 9 => i32, 10 => i64, 11 => i128, 12 => isize,
         13 => f32, 14 => f64);

impl Wire for bool {
    fn schema(out: &mut Vec<u8>) {
        out.push(15);
    }
    fn encode(&self, out: &mut Vec<u8>) -> io::Result<()> {
        u8::from(*self).encode(out)
    }
    fn decode(input: &mut &[u8]) -> io::Result<Self> {
        match u8::decode(input)? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(invalid("invalid bool")),
        }
    }
}

impl Wire for () {
    fn schema(out: &mut Vec<u8>) {
        out.push(16);
    }
    fn encode(&self, _: &mut Vec<u8>) -> io::Result<()> {
        Ok(())
    }
    fn decode(_: &mut &[u8]) -> io::Result<Self> {
        Ok(())
    }
}

impl Wire for String {
    fn schema(out: &mut Vec<u8>) {
        out.push(17);
    }
    fn encode(&self, out: &mut Vec<u8>) -> io::Result<()> {
        self.len().encode(out)?;
        put(out, self.as_bytes())
    }
    fn decode(input: &mut &[u8]) -> io::Result<Self> {
        let n = usize::decode(input)?;
        String::from_utf8(take(input, n)?.to_vec()).map_err(|_| invalid("invalid UTF-8"))
    }
}

impl<T: Wire, const N: usize> Wire for [T; N] {
    fn schema(out: &mut Vec<u8>) {
        out.push(18);
        out.extend_from_slice(&N.to_le_bytes());
        T::schema(out);
    }
    fn encode(&self, out: &mut Vec<u8>) -> io::Result<()> {
        for v in self {
            v.encode(out)?;
        }
        Ok(())
    }
    fn decode(input: &mut &[u8]) -> io::Result<Self> {
        let mut values = Vec::new();
        for _ in 0..N {
            values.push(T::decode(input)?);
        }
        values
            .try_into()
            .map_err(|_| invalid("invalid array length"))
    }
}

impl<T: Wire> Wire for Vec<T> {
    fn schema(out: &mut Vec<u8>) {
        out.push(19);
        T::schema(out);
    }
    fn encode(&self, out: &mut Vec<u8>) -> io::Result<()> {
        if self.len() > MAX_BYTES {
            return Err(invalid("too many vector elements"));
        }
        self.len().encode(out)?;
        for v in self {
            v.encode(out)?;
        }
        Ok(())
    }
    fn decode(input: &mut &[u8]) -> io::Result<Self> {
        let n = usize::decode(input)?;
        if n > MAX_BYTES {
            return Err(invalid("too many vector elements"));
        }
        let mut values = Vec::new();
        for _ in 0..n {
            values.push(T::decode(input)?);
        }
        Ok(values)
    }
}

impl<T: Wire, E: Wire> Wire for Result<T, E> {
    fn schema(out: &mut Vec<u8>) {
        out.push(20);
        T::schema(out);
        E::schema(out);
    }
    fn encode(&self, out: &mut Vec<u8>) -> io::Result<()> {
        self.is_ok().encode(out)?;
        match self {
            Ok(v) => v.encode(out),
            Err(e) => e.encode(out),
        }
    }
    fn decode(input: &mut &[u8]) -> io::Result<Self> {
        Ok(if bool::decode(input)? {
            Ok(T::decode(input)?)
        } else {
            Err(E::decode(input)?)
        })
    }
}

macro_rules! tuple {
    ($tag:literal, $($index:tt $ty:ident),+) => {
        impl<$($ty: Wire),+> Wire for ($($ty,)+) {
            fn schema(out: &mut Vec<u8>) {
                out.push($tag);
                $($ty::schema(out);)+
            }
            fn encode(&self, out: &mut Vec<u8>) -> io::Result<()> {
                $(self.$index.encode(out)?;)+
                Ok(())
            }
            fn decode(input: &mut &[u8]) -> io::Result<Self> {
                Ok(($($ty::decode(input)?,)+))
            }
        }
    };
}

tuple!(21, 0 A);
tuple!(22, 0 A, 1 B);
tuple!(23, 0 A, 1 B, 2 C);
tuple!(24, 0 A, 1 B, 2 C, 3 D);
tuple!(25, 0 A, 1 B, 2 C, 3 D, 4 E);
tuple!(26, 0 A, 1 B, 2 C, 3 D, 4 E, 5 F);
tuple!(27, 0 A, 1 B, 2 C, 3 D, 4 E, 5 F, 6 G);
tuple!(28, 0 A, 1 B, 2 C, 3 D, 4 E, 5 F, 6 G, 7 H);

pub fn signature<A: Wire, R: Wire>() -> Vec<u8> {
    let mut bytes = Vec::new();
    A::schema(&mut bytes);
    R::schema(&mut bytes);
    bytes
}

pub fn decode<T: Wire>(mut input: &[u8]) -> io::Result<T> {
    let value = T::decode(&mut input)?;
    if !input.is_empty() {
        return Err(invalid("unexpected trailing bytes"));
    }
    Ok(value)
}
