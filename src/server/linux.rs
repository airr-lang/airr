//! Single compiler thread. Socket backpressure bounds pending work without
//! queueing complete copies of every editor buffer in the service.
use super::{Mode, Request, Service};
use crate::CommandError;
#[cfg(feature = "lsp")]
use crate::lsp;
use rustix::{
    event::{PollFd, PollFlags, Timespec, poll},
    net::sockopt::socket_peercred,
    process::geteuid,
};
use serde::{Serialize, de::DeserializeOwned};
use serde_json::Value;
use std::{
    env,
    ffi::OsString,
    fs,
    hash::{DefaultHasher, Hash, Hasher},
    io::{self, Read, Write},
    os::{
        linux::net::SocketAddrExt,
        unix::{
            fs::MetadataExt,
            net::{SocketAddr, UnixListener, UnixStream},
        },
    },
    process::{Command, Stdio},
    time::{Duration, Instant},
};

const MAX_FRAME: usize = 64 * 1024 * 1024;
const IDLE: Duration = Duration::from_secs(900);
const PROTOCOL: &str = "airr-compiler-v1";

fn identity(process: &str) -> io::Result<u64> {
    let mut hash = DefaultHasher::new();
    for file in ["exe", "ns/mnt"] {
        let stat = fs::metadata(format!("/proc/{process}/{file}"))?;
        (stat.dev(), stat.ino()).hash(&mut hash);
    }
    fs::read(format!("/proc/{process}/cgroup"))?.hash(&mut hash);
    Ok(hash.finish())
}

fn address() -> io::Result<SocketAddr> {
    // Abstract sockets disappear on close, including after a crash. The name
    // separates builds and runtime directories; it grants no access by itself.
    let mut hash = DefaultHasher::new();
    env::var_os("XDG_RUNTIME_DIR").hash(&mut hash);
    let name = format!(
        "{PROTOCOL}-{}-{:x}-{:x}",
        geteuid().as_raw(),
        identity("self")?,
        hash.finish()
    );
    SocketAddr::from_abstract_name(name)
}

fn validate(socket: &UnixStream) -> io::Result<()> {
    let peer = socket_peercred(socket)?;
    if peer.uid != geteuid() || identity(&peer.pid.as_raw_pid().to_string())? != identity("self")? {
        return Err(io::Error::other("incompatible compiler service peer"));
    }
    socket.set_write_timeout(Some(Duration::from_secs(5)))
}

fn read<T: DeserializeOwned>(socket: &mut UnixStream) -> io::Result<T> {
    let mut size = [0; 4];
    socket.read_exact(&mut size)?;
    let len = u32::from_be_bytes(size) as usize;
    if len > MAX_FRAME {
        return Err(io::Error::other("oversized compiler request"));
    }
    let mut bytes = vec![0; len];
    socket.read_exact(&mut bytes)?;
    serde_json::from_slice(&bytes).map_err(io::Error::other)
}

fn write(socket: &mut UnixStream, message: &impl Serialize) -> io::Result<()> {
    let bytes = serde_json::to_vec(message)?;
    if bytes.len() > MAX_FRAME {
        return Err(io::Error::other("oversized compiler response"));
    }
    socket.write_all(&(bytes.len() as u32).to_be_bytes())?;
    socket.write_all(&bytes)
}

pub(crate) struct Connection(UnixStream);

impl Connection {
    fn connect() -> io::Result<Self> {
        let socket = UnixStream::connect_addr(&address()?)?;
        validate(&socket)?;
        socket.set_read_timeout(Some(Duration::from_secs(30)))?;
        Ok(Self(socket))
    }

    pub fn open(mode: Mode) -> Option<Self> {
        match mode {
            Mode::Off => None,
            Mode::Existing => Self::connect().ok(),
            Mode::Auto => start(None).ok(),
        }
    }

    pub(super) fn exchange(&mut self, req: &Request) -> io::Result<Value> {
        write(&mut self.0, req)?;
        read(&mut self.0)
    }
}

fn start(limit: Option<usize>) -> io::Result<Connection> {
    if let Ok(client) = Connection::connect() {
        return Ok(client);
    }
    let mut command = Command::new("/proc/self/exe");
    command.args(["server", "serve"]);
    for key in ["AIRR_CONST_BACKEND", "AIRR_TEST_IR_DIR", "AIRR_GPU_IR_DIR"] {
        command.env_remove(key);
    }
    if let Some(size) = limit {
        command.args(["--cache-size-mb", &size.to_string()]);
    }
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()?;
    // The kernel serializes concurrent bind attempts. A losing starter can
    // still connect to the winner.
    for _ in 0..200 {
        std::thread::sleep(Duration::from_millis(10));
        if let Ok(client) = Connection::connect() {
            return Ok(client);
        }
        if child.try_wait()?.is_some() {
            break;
        }
    }
    Err(io::Error::other("could not start compiler service"))
}

pub(super) fn command(args: &[OsString], usage: &str) -> Result<(), CommandError> {
    let fail = |e: io::Error| CommandError::Failure(format!("Compiler service: {e}"));
    let invalid = || CommandError::Usage(usage.into());
    match args {
        [cmd, rest @ ..] if cmd == "start" || cmd == "serve" => {
            let limit = match rest {
                [] => None,
                [flag, n] if flag == "--cache-size-mb" => Some(
                    n.to_str()
                        .and_then(|v| v.parse().ok())
                        .ok_or_else(invalid)?,
                ),
                _ => return Err(invalid()),
            };
            if cmd == "serve" {
                let _ = rustix::process::setsid();
                return serve(limit).map_err(fail);
            }
            let status = start(limit)
                .and_then(|mut c| c.exchange(&Request::Status))
                .map_err(fail)?;
            if limit.is_some() && status["cacheOverrideMB"].as_u64() != limit.map(|n| n as u64) {
                return Err("Compiler service already running with a different limit. Stop it before changing the limit.".to_owned().into());
            }
            println!(
                "AirR compiler service running (pid {}, {} MiB cache)",
                status["pid"], status["cacheSizeMB"]
            );
        }
        [cmd, rest @ ..]
            if cmd == "status" && (rest.is_empty() || matches!(rest, [opt] if opt == "--json")) =>
        {
            let status = match Connection::connect() {
                Ok(mut c) => c.exchange(&Request::Status).map_err(fail)?,
                Err(e) if e.kind() == io::ErrorKind::ConnectionRefused => {
                    serde_json::json!({"running":false})
                }
                Err(e) => return Err(fail(e)),
            };
            if rest.is_empty() {
                println!("{}", serde_json::to_string_pretty(&status).unwrap());
            } else {
                println!("{status}");
            }
        }
        [cmd] if cmd == "stop" => match Connection::connect() {
            Ok(mut c) => {
                c.exchange(&Request::Stop).map_err(fail)?;
            }
            Err(e) if e.kind() == io::ErrorKind::ConnectionRefused => {}
            Err(e) => return Err(fail(e)),
        },
        _ => return Err(invalid()),
    }
    Ok(())
}

struct Client {
    socket: UnixStream,
    #[cfg(feature = "lsp")]
    editor: lsp::Server,
}

fn serve(limit: Option<usize>) -> io::Result<()> {
    let listener = UnixListener::bind_addr(&address()?)?;
    let mut service = Service {
        limit,
        ..Service::default()
    };
    let mut clients: Vec<Client> = Vec::new();
    let mut active = Instant::now();
    loop {
        if clients.is_empty() && active.elapsed() >= IDLE {
            break;
        }
        let requested = limit;
        #[cfg(feature = "lsp")]
        let requested = requested.or_else(|| clients.iter().filter_map(|c| c.editor.budget).min());
        service.cache.configure(requested);
        let mut fds = vec![PollFd::new(&listener, PollFlags::IN)];
        fds.extend(
            clients
                .iter()
                .map(|c| PollFd::new(&c.socket, PollFlags::IN)),
        );
        match poll(
            &mut fds,
            Some(&Timespec {
                tv_sec: 2,
                tv_nsec: 0,
            }),
        ) {
            Ok(0) | Err(rustix::io::Errno::INTR) => continue,
            Err(e) => return Err(e.into()),
            Ok(_) => {}
        }
        active = Instant::now();
        let ready: Vec<_> = fds.iter().map(|fd| !fd.revents().is_empty()).collect();
        drop(fds);
        for i in (0..clients.len()).rev() {
            if !ready[i + 1] {
                continue;
            }
            let client = &mut clients[i];
            let Ok(req) = read::<Request>(&mut client.socket) else {
                clients.swap_remove(i);
                continue;
            };
            if matches!(req, Request::Stop) {
                drop(listener);
                return write(&mut client.socket, &Value::Null);
            }
            let report = matches!(req, Request::Status);
            let reply = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                service.request(
                    req,
                    #[cfg(feature = "lsp")]
                    &mut client.editor,
                )
            }));
            let Ok(mut msg) = reply else {
                clients.swap_remove(i);
                continue;
            };
            if report {
                #[cfg(feature = "lsp")]
                let buffers: usize = clients.iter().map(|c| c.editor.buffer_bytes()).sum();
                #[cfg(not(feature = "lsp"))]
                let buffers = 0;
                let rss = fs::read_to_string("/proc/self/status")
                    .ok()
                    .and_then(|text| {
                        text.lines().find_map(|line| {
                            line.strip_prefix("VmRSS:")?
                                .split_whitespace()
                                .next()?
                                .parse::<usize>()
                                .ok()?
                                .checked_mul(1024)
                        })
                    });
                msg["rssBytes"] = serde_json::json!(rss);
                msg["bufferBytes"] = serde_json::json!(buffers);
                msg["cacheSource"] = Value::from(if limit.is_some() {
                    "command"
                } else if requested.is_some() {
                    "editor"
                } else {
                    "auto"
                });
            }
            if write(&mut clients[i].socket, &msg).is_err() {
                clients.swap_remove(i);
            }
        }
        if ready[0] {
            let (socket, _) = listener.accept()?;
            if clients.len() < 64 && validate(&socket).is_ok() {
                socket.set_read_timeout(Some(Duration::from_secs(2)))?;
                clients.push(Client {
                    socket,
                    #[cfg(feature = "lsp")]
                    editor: {
                        let mut editor = lsp::Server::default();
                        editor.workspace.cache = service.cache.clone();
                        editor
                    },
                });
            }
        }
    }
    Ok(())
}
