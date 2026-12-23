use super::*;

pub const LIMIT: usize = 8 * 1024 * 1024;

#[derive(Serialize, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Target {
    pub task_id: String,
    pub base_revision: u64,
    pub task_version: u64,
    pub assignment_version: u64,
    pub body_version: u64,
    pub draft: String,
}

#[derive(Serialize, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub version: u32,
    pub run_id: String,
    pub session_id: String,
    pub request_id: String,
    pub method: String,
    pub plan_version: u64,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub plan_sha256: String,
    pub targets: Vec<Target>,
    pub data: Json,
}

#[derive(Serialize, Deserialize)]
pub struct Envelope {
    pub credential: String,
    pub request: Request,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub attempt: Option<String>,
}

#[derive(Serialize, Deserialize)]
pub struct Session {
    pub agent: String,
    pub session_id: String,
    pub run_id: String,
    pub credential: String,
    pub socket: PathBuf,
}

pub fn send(stream: &mut impl Write, value: &impl Serialize) -> Result<()> {
    let bytes = serde_json::to_vec(value)?;
    ensure!(bytes.len() <= LIMIT, "frame too large");
    stream.write_all(&(bytes.len() as u32).to_be_bytes())?;
    stream.write_all(&bytes)?;
    Ok(())
}
pub fn receive<T: serde::de::DeserializeOwned>(stream: &mut impl Read) -> Result<T> {
    let mut len = [0; 4];
    stream.read_exact(&mut len)?;
    let len = u32::from_be_bytes(len) as usize;
    ensure!((1..=LIMIT).contains(&len), "invalid frame size");
    let mut data = vec![0; len];
    stream.read_exact(&mut data)?;
    Ok(serde_json::from_slice(&data)?)
}
// Linux sun_path is short. Use a directory handle even in deep project trees.
pub fn socket<T>(path: &Path, open: impl FnOnce(&Path) -> std::io::Result<T>) -> Result<T> {
    use std::os::fd::AsRawFd;
    let dir = fs::File::open(path.parent().context("missing socket directory")?)?;
    let base = PathBuf::from(format!("/proc/self/fd/{}", dir.as_raw_fd()));
    Ok(open(
        &base.join(path.file_name().context("missing socket name")?),
    )?)
}

pub fn call(s: &Session, r: Request) -> Result<Json> {
    call_attempt(s, r, std::env::var("AIRR_GALACTIC_ATTEMPT").ok())
}
pub fn call_attempt(s: &Session, r: Request, attempt: Option<String>) -> Result<Json> {
    let mut stream = socket(&s.socket, |p| UnixStream::connect(p))?;
    send(
        &mut stream,
        &Envelope {
            credential: s.credential.clone(),
            request: r,
            attempt,
        },
    )?;
    receive(&mut stream)
}
