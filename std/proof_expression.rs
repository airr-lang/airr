//! First-order proof search. Pattern symbols belong to a single request.
//! An answer can apply the offered terms, but cannot introduce a declaration,
//! resolve a name, or supply its own typing judgment.
use super::CandidateReader;
use std::io;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pattern {
    /// An opaque constant instance, universe sort or numeral.
    Symbol(u32),
    /// Position in the original telescope, including hypotheses.
    Local(u32),
    /// De Bruijn index inside this pattern.
    Bound(u32),
    Apply(Box<Self>, Box<Self>),
    Forall(Box<Self>, Box<Self>),
    Exists(Box<Self>, Box<Self>),
    Lambda(Box<Self>, Box<Self>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedInput {
    pub term: Pattern,
    pub ty: Pattern,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedGoal {
    pub locals: u32,
    pub target: Pattern,
    pub inputs: Vec<TypedInput>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Application {
    Input(u32),
    Apply(Box<Self>, Box<Self>),
}

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into())
}

fn tag(reader: &mut CandidateReader<'_>) -> io::Result<u8> {
    let mut tag = [0];
    reader.read_exact(&mut tag)?;
    Ok(tag[0])
}

struct Limits {
    nodes: usize,
    locals: u32,
}

impl Limits {
    fn new(locals: u32, inputs: usize) -> io::Result<Self> {
        if inputs == 0 || inputs > TypedGoal::MAX_INPUTS || locals > TypedGoal::MAX_LOCALS {
            return Err(invalid("invalid expression input or local count"));
        }
        Ok(Self { nodes: 0, locals })
    }

    fn enter(&mut self, depth: usize) -> io::Result<()> {
        self.nodes += 1;
        if depth >= TypedGoal::MAX_DEPTH || self.nodes > TypedGoal::MAX_NODES {
            return Err(invalid(format!(
                "expression node {} exceeds depth or node limit",
                self.nodes - 1
            )));
        }
        Ok(())
    }

    fn leaf(&self, kind: u8, id: u32, bound: u32) -> io::Result<Pattern> {
        match kind {
            0 if id < TypedGoal::MAX_NODES as u32 => Ok(Pattern::Symbol(id)),
            1 if id < self.locals => Ok(Pattern::Local(id)),
            2 if id < bound => Ok(Pattern::Bound(id)),
            _ => Err(invalid(format!(
                "invalid expression reference at node {}",
                self.nodes - 1
            ))),
        }
    }

    fn write(
        &mut self,
        e: &Pattern,
        depth: usize,
        bound: u32,
        out: &mut Vec<u8>,
    ) -> io::Result<()> {
        use Pattern::*;
        self.enter(depth)?;
        let kind = match e {
            Symbol(_) => 0,
            Local(_) => 1,
            Bound(_) => 2,
            Apply(..) => 3,
            Forall(..) => 4,
            Exists(..) => 5,
            Lambda(..) => 6,
        };
        out.push(kind);
        match e {
            Symbol(id) | Local(id) | Bound(id) => {
                self.leaf(kind, *id, bound)?;
                out.extend(id.to_le_bytes());
            }
            Apply(x, y) | Forall(x, y) | Exists(x, y) | Lambda(x, y) => {
                self.write(x, depth + 1, bound, out)?;
                self.write(y, depth + 1, bound + u32::from(kind != 3), out)?;
            }
        }
        Ok(())
    }

    fn read(
        &mut self,
        reader: &mut CandidateReader<'_>,
        depth: usize,
        bound: u32,
    ) -> io::Result<Pattern> {
        self.enter(depth)?;
        let kind = tag(reader)?;
        let binary = match kind {
            0..=2 => return self.leaf(kind, reader.word()?, bound),
            3 => Pattern::Apply,
            4 => Pattern::Forall,
            5 => Pattern::Exists,
            6 => Pattern::Lambda,
            _ => {
                return Err(invalid(format!(
                    "invalid expression tag at node {}",
                    self.nodes - 1
                )));
            }
        };
        let x = self.read(reader, depth + 1, bound)?;
        let y = self.read(reader, depth + 1, bound + u32::from(kind != 3))?;
        Ok(binary(Box::new(x), Box::new(y)))
    }
}

impl TypedGoal {
    pub const MAX_INPUTS: usize = 256;
    pub const MAX_LOCALS: u32 = 65_536;
    pub const MAX_NODES: usize = 4096;
    pub const MAX_DEPTH: usize = 64;

    pub fn to_bytes(&self) -> io::Result<Vec<u8>> {
        let mut limits = Limits::new(self.locals, self.inputs.len())?;
        let mut out = self.locals.to_le_bytes().to_vec();
        out.extend((self.inputs.len() as u32).to_le_bytes());
        limits.write(&self.target, 0, 0, &mut out)?;
        for input in &self.inputs {
            limits.write(&input.term, 0, 0, &mut out)?;
            limits.write(&input.ty, 0, 0, &mut out)?;
        }
        Ok(out)
    }

    pub fn from_bytes(data: &[u8]) -> io::Result<Self> {
        CandidateReader::from_slice(data, |reader| {
            let locals = reader.word()?;
            let n = reader.word()? as usize;
            let mut limits = Limits::new(locals, n)?;
            let target = limits.read(reader, 0, 0)?;
            let mut inputs = Vec::with_capacity(n);
            for _ in 0..n {
                let term = limits.read(reader, 0, 0)?;
                let ty = limits.read(reader, 0, 0)?;
                inputs.push(TypedInput { term, ty });
            }
            Ok(Self {
                locals,
                target,
                inputs,
            })
        })
    }
}

impl Application {
    pub const MAX_DEPTH: usize = 32;
    pub const MAX_NODES: usize = 127;

    fn enter(nodes: &mut usize, depth: usize) -> io::Result<usize> {
        let index = *nodes;
        if depth >= Self::MAX_DEPTH || index >= Self::MAX_NODES {
            return Err(invalid(format!(
                "application node {index} exceeds depth or node limit"
            )));
        }
        *nodes += 1;
        Ok(index)
    }

    /// The caller supplies the original number of arguments for both directions.
    pub fn to_bytes(&self, inputs: usize) -> io::Result<Vec<u8>> {
        fn emit(
            term: &Application,
            n: usize,
            depth: usize,
            nodes: &mut usize,
            out: &mut Vec<u8>,
        ) -> io::Result<()> {
            let index = Application::enter(nodes, depth)?;
            match term {
                Application::Input(i) => {
                    Application::check(*i, n, index)?;
                    out.push(0);
                    out.extend(i.to_le_bytes());
                }
                Application::Apply(f, x) => {
                    out.push(1);
                    emit(f, n, depth + 1, nodes, out)?;
                    emit(x, n, depth + 1, nodes, out)?;
                }
            }
            Ok(())
        }
        let mut out = vec![];
        emit(self, inputs, 0, &mut 0, &mut out)?;
        Ok(out)
    }

    fn check(i: u32, inputs: usize, index: usize) -> io::Result<()> {
        if inputs > TypedGoal::MAX_INPUTS || i as usize >= inputs {
            return Err(invalid(format!(
                "unknown input {i} at application node {index}"
            )));
        }
        Ok(())
    }

    pub fn read(reader: &mut CandidateReader<'_>, inputs: usize) -> io::Result<Self> {
        fn parse(
            reader: &mut CandidateReader<'_>,
            n: usize,
            depth: usize,
            nodes: &mut usize,
        ) -> io::Result<Application> {
            let index = Application::enter(nodes, depth)?;
            match tag(reader)? {
                0 => {
                    let i = reader.word()?;
                    Application::check(i, n, index)?;
                    Ok(Application::Input(i))
                }
                1 => {
                    let f = parse(reader, n, depth + 1, nodes)?;
                    let x = parse(reader, n, depth + 1, nodes)?;
                    Ok(Application::Apply(Box::new(f), Box::new(x)))
                }
                _ => Err(invalid(format!("invalid tag at application node {index}"))),
            }
        }
        parse(reader, inputs, 0, &mut 0)
    }
}
