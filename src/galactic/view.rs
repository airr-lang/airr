//! Read only explicitly selected archives. The browser never supplies a
//! filesystem path, command line or Git expression.
use super::*;
use tiny_http::{Header, Method, Response, Server};

fn rows(root: &Path, db: &Connection, after: i64, agent: Option<&str>) -> Result<Vec<Json>> {
    let mut statement = db.prepare(
        "SELECT seq,at,agent,session_id,request_id,method,status,revision,detail FROM events
        WHERE seq>? AND (? IS NULL OR agent=?) ORDER BY seq",
    )?;
    let mut events = vec![];
    let mut rows = statement.query(params![after, agent, agent])?;
    while let Some(row) = rows.next()? {
        let mut detail: Json = serde_json::from_str(&row.get::<_, String>(8)?)?;
        if let Some(key) = detail["object"].as_str() {
            detail["input"] = serde_json::from_slice(&archive::object(root, key)?)?;
        }
        events.push(
            json!({"seq":row.get::<_,i64>(0)?,"at":row.get::<_,String>(1)?,
            "agent":row.get::<_,String>(2)?,"session_id":row.get::<_,Option<String>>(3)?,
            "request_id":row.get::<_,Option<String>>(4)?,"method":row.get::<_,String>(5)?,
            "status":row.get::<_,String>(6)?,"revision":row.get::<_,i64>(7)?,"detail":detail}),
        );
    }
    Ok(events)
}

pub fn events(mut args: Vec<String>) -> Result<()> {
    let agent = option(&mut args, "--agent")?;
    let mut after = option(&mut args, "--after")?
        .map(|n| n.parse::<i64>())
        .transpose()?
        .unwrap_or(0);
    let follow = flag(&mut args, "--follow");
    ensure!(args.len() == 1, "{HELP}");
    let root = Path::new(&args[0]);
    let db = archive::database(root)?;
    loop {
        for event in rows(root, &db, after, agent.as_deref())? {
            println!("{event}");
            after = event["seq"].as_i64().unwrap();
        }
        if !follow {
            break;
        }
        std::thread::sleep(Duration::from_millis(300));
    }
    Ok(())
}

fn read_route(root: &Path, db: &Connection, url: &str) -> Result<String> {
    if url == "/summary" {
        return if harness::managed(db) {
            Ok(harness::summary(root, db)?.to_string())
        } else {
            Ok("null".into())
        };
    }
    if let Some(after) = url.strip_prefix("/events/") {
        return Ok(serde_json::to_string(&rows(
            root,
            db,
            after.parse()?,
            None,
        )?)?);
    }
    let rev = url
        .strip_prefix("/revision/")
        .context("unknown route")?
        .parse::<u64>()?;
    let text = archive::source(root, db, rev)?;
    let old = archive::source(root, db, rev.saturating_sub(1))?;
    let snapshot = archive::revision(db, rev)?;
    let tasks = snapshot.tasks.iter().map(Task::summary).collect::<Vec<_>>();
    Ok(
        json!({"source":text,"previous":old,"tasks":tasks,"digest":snapshot.source_sha256})
            .to_string(),
    )
}

pub fn serve(mut args: Vec<String>) -> Result<()> {
    let no_open = flag(&mut args, "--no-open");
    ensure!(args.len() == 1, "{HELP}");
    let root = Path::new(&args[0]);
    let db = archive::database(root)?;
    let server = Server::http("127.0.0.1:0").map_err(|e| anyhow::anyhow!("{e}"))?;
    let host = server.server_addr().to_string();
    let address = format!("http://{host}/");
    println!("{address}");
    if !no_open
        && (std::env::var_os("DISPLAY").is_some() || std::env::var_os("WAYLAND_DISPLAY").is_some())
    {
        let _ = Command::new("xdg-open").arg(address).spawn();
    }
    for req in server.incoming_requests() {
        let local = req
            .headers()
            .iter()
            .any(|h| h.field.equiv("Host") && h.value.as_str() == host);
        let (body, code, mime) = if !local || req.method() != &Method::Get {
            ("read only".into(), 403, "text/plain")
        } else if req.url() == "/" {
            (include_str!("view.html").into(), 200, "text/html")
        } else {
            match read_route(root, &db, req.url()) {
                Ok(data) => (data, 200, "application/json"),
                Err(e) => (e.to_string(), 404, "text/plain"),
            }
        };
        let response=Response::from_string(body).with_status_code(code)
            .with_header(Header::from_bytes("Content-Type",format!("{mime}; charset=utf-8")).unwrap())
            .with_header(Header::from_bytes("Cache-Control","no-store").unwrap())
            .with_header(Header::from_bytes("Content-Security-Policy","default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; connect-src 'self'; frame-ancestors 'none'").unwrap());
        let _ = req.respond(response);
    }
    Ok(())
}
