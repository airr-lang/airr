//! Single-writer JSON-RPC server. Read ahead so cancellation can be observed
//! while checking a document. Analysis snapshots stay on the compiler thread.
mod completion;
mod document;
mod navigation;
use crate::{
    analysis::{Document, Workspace, traits},
    workspace::Inputs,
};
use serde_json::{Value, json};
use std::{
    collections::HashMap,
    io::{self, BufRead, Write},
    path::PathBuf,
    process::ExitCode,
    sync::{
        Arc, Condvar, Mutex,
        atomic::{AtomicU64, Ordering},
        mpsc,
    },
};

fn read(input: &mut impl BufRead) -> io::Result<Option<(Value, usize)>> {
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, "Invalid language server frame");
    let mut length = None;
    let mut header = String::new();
    loop {
        header.clear();
        if input.read_line(&mut header)? == 0 {
            return Ok(None);
        }
        if header.trim().is_empty() {
            break;
        }
        if let Some((name, n)) = header.split_once(':')
            && name.eq_ignore_ascii_case("Content-Length")
        {
            length = n.trim().parse::<usize>().ok();
        }
    }
    let mut bytes = vec![
        0;
        length
            .filter(|&n| n <= 64 * 1024 * 1024)
            .ok_or_else(invalid)?
    ];
    input.read_exact(&mut bytes)?;
    Ok(Some((serde_json::from_slice(&bytes)?, bytes.len())))
}

fn send(out: &mut impl Write, response: Value) -> io::Result<()> {
    let body = serde_json::to_vec(&response)?;
    write!(out, "Content-Length: {}\r\n\r\n", body.len())?;
    out.write_all(&body)?;
    out.flush()
}

const FILE_SCHEME: &str = "file";

fn path(uri: &str) -> Option<PathBuf> {
    let (scheme, address) = uri.split_once("://")?;
    let (authority, path) = address.split_at(address.find('/')?);
    if scheme != FILE_SCHEME || !matches!(authority, "" | "localhost") || path.contains(['?', '#'])
    {
        return None;
    }
    Some(
        percent_encoding::percent_decode_str(path)
            .decode_utf8()
            .ok()?
            .into_owned()
            .into(),
    )
}

fn file_uri(path: &str) -> String {
    use percent_encoding::{AsciiSet, CONTROLS, utf8_percent_encode};
    const ESCAPE: &AsciiSet = &CONTROLS.add(b' ').add(b'%').add(b'#').add(b'?');
    format!("{FILE_SCHEME}://{}", utf8_percent_encode(path, ESCAPE))
}

fn imported_location(target: &crate::analysis::Imported) -> Value {
    let uri = file_uri(&target.path);
    let pos = |character| json!({"line":target.line,"character":character});
    json!({"uri":uri,"range":{"start":pos(target.column),"end":pos(target.column+target.length)}})
}

#[derive(Default)]
pub(crate) struct Server {
    pub workspace: Workspace,
    pub budget: Option<usize>,
    settings: Value,
    refresh: bool,
    serial: u64,
    shutdown: bool,
    initialized: bool,
}

pub(crate) type Response = Result<Value, (i32, String)>;
const INVALID: i32 = -32602;

impl Drop for Server {
    fn drop(&mut self) {
        for doc in self.workspace.documents.values() {
            self.workspace.cache.remove(doc.key);
        }
    }
}

impl Server {
    pub(crate) fn buffer_bytes(&self) -> usize {
        self.workspace
            .documents
            .values()
            .map(|d| d.text.capacity())
            .sum()
    }

    pub(crate) fn notify(
        &mut self,
        method: &str,
        params: &Value,
        out: &mut impl Write,
    ) -> io::Result<()> {
        let item = &params["textDocument"];
        let uri = item["uri"].as_str().unwrap_or_default();
        let mut refresh = false;
        match method {
            "workspace/didChangeWorkspaceFolders" => {
                self.change_roots(&params["event"]["removed"], &params["event"]["added"]);
            }
            "textDocument/didOpen" | "textDocument/didChange" => {
                let text = if method.ends_with("didOpen") {
                    &item["text"]
                } else {
                    let Some(change) = params["contentChanges"].as_array().and_then(|a| a.last())
                    else {
                        return Ok(());
                    };
                    if !change["range"].is_null() || !self.workspace.documents.contains_key(uri) {
                        return Ok(());
                    }
                    &change["text"]
                };
                if let (Some(path), Some(text), Some(version)) =
                    (path(uri), text.as_str(), item["version"].as_i64())
                {
                    if method.ends_with("didChange")
                        && self
                            .workspace
                            .documents
                            .get(uri)
                            .is_some_and(|doc| doc.version >= version)
                    {
                        return Ok(());
                    }
                    // Keep the previous snapshot available for function reuse.
                    // Cache::index checks the new text and all dependency inputs.
                    let key = self
                        .workspace
                        .documents
                        .get(uri)
                        .map_or_else(|| self.workspace.cache.key(), |doc| doc.key);
                    let next = Document::new(path, text.into(), version, key);
                    self.workspace.documents.insert(uri.to_owned(), next);
                    refresh = self.workspace.documents.len() > 1;
                }
            }
            "textDocument/didClose" => {
                if let Some(old) = self.workspace.documents.remove(uri) {
                    self.workspace.cache.remove(old.key);
                    refresh = !self.workspace.documents.is_empty();
                }
            }
            "workspace/didChangeConfiguration" => {
                self.settings = params["settings"]["airr"]["inlayHints"].clone();
                if let Some(size) = params["settings"]["airr"]["server"].get("cacheSizeMB") {
                    self.budget = size.as_u64().map(|n| n as usize);
                }
                refresh = true;
            }
            "workspace/didChangeWatchedFiles" => refresh = true,
            _ => {}
        }
        if refresh && self.refresh {
            self.serial += 1;
            send(
                out,
                json!({"jsonrpc":"2.0","id":format!("refresh-{}",self.serial),"method":"workspace/inlayHint/refresh"}),
            )?;
        }
        Ok(())
    }

    pub(crate) fn request(&mut self, method: &str, params: &Value) -> Response {
        if self.shutdown {
            return Err((-32600, "Server shut down".into()));
        }
        if method == "initialize" && !self.initialized {
            self.initialized = true;
            self.change_roots(&Value::Null, &params["workspaceFolders"]);
            if self.workspace.roots.is_empty()
                && let Some(root) = params["rootUri"]
                    .as_str()
                    .and_then(path)
                    .or_else(|| params["rootPath"].as_str().map(PathBuf::from))
                && root.is_absolute()
            {
                self.workspace.roots.insert(root);
            }
            self.budget = params["initializationOptions"]["cacheSizeMB"]
                .as_u64()
                .map(|n| n as usize);
            self.refresh =
                params["capabilities"]["workspace"]["inlayHint"]["refreshSupport"] == true;
            self.settings = params["initializationOptions"]["inlayHints"].clone();
            return Ok(json!({
                "serverInfo":{"name":"airr","version":env!("CARGO_PKG_VERSION")},
                "capabilities":{
                    "positionEncoding":"utf-16", "textDocumentSync":{"openClose":true,"change":1},
                    "completionProvider":{"triggerCharacters":[".",":","$"]},
                    "inlayHintProvider":true,"hoverProvider":true,"definitionProvider":true,
                    "implementationProvider":true,
                    "referencesProvider":true,"documentHighlightProvider":true,
                    "workspaceSymbolProvider":true,"callHierarchyProvider":true,
                    "workspace":{"workspaceFolders":{"supported":true,"changeNotifications":true}},
                    "documentSymbolProvider":true,"foldingRangeProvider":true,
                    "documentFormattingProvider":true,"documentRangeFormattingProvider":true,
                    "semanticTokensProvider":{"legend":{"tokenTypes":document::CLASSES,"tokenModifiers":[]},"full":true},
                    "experimental":{"airrPreviewRust":true}
                }
            }));
        }
        if !self.initialized {
            return Err((-32002, "Initialize first".into()));
        }
        if method == "shutdown" {
            self.shutdown = true;
            return Ok(Value::Null);
        }
        if method == "workspace/symbol" {
            return self.workspace_symbols(params["query"].as_str().unwrap_or_default());
        }
        if matches!(
            method,
            "callHierarchy/incomingCalls" | "callHierarchy/outgoingCalls"
        ) {
            return self.hierarchy(method, &params["item"]);
        }
        if !method.starts_with("textDocument/")
            && !matches!(method, "airr/previewRust" | "airr/previewOptions")
        {
            return Err((-32601, "Method not found".into()));
        }
        let item = &params["textDocument"];
        let uri = item["uri"]
            .as_str()
            .ok_or_else(|| (INVALID, "Expected URI".into()))?;
        let Some(doc) = self.workspace.documents.get(uri) else {
            return Err((-32801, "Document is closed".into()));
        };
        if item["version"]
            .as_i64()
            .is_some_and(|version| version != doc.version)
        {
            return Err((-32801, "Document changed".into()));
        }
        if matches!(
            method,
            "textDocument/formatting" | "textDocument/rangeFormatting"
        ) {
            let selection = if method == "textDocument/rangeFormatting" {
                let range = &params["range"];
                let start = doc.offset(&range["start"]);
                let end = doc.offset(&range["end"]);
                match (start, end) {
                    (Some(a), Some(b)) if a <= b => Some(a..b),
                    _ => return Err((INVALID, "Expected formatting range".into())),
                }
            } else {
                None
            };
            return doc.formatting(&params["options"], selection);
        }
        let inputs = Inputs::new(
            &self.workspace.cache,
            self.workspace
                .documents
                .values()
                .map(|d| (d.path.as_path(), d.text.as_str())),
        );
        if method == "airr/previewRust" {
            let options =
                serde_json::from_value(params.get("options").cloned().unwrap_or_else(|| json!({})))
                    .map_err(|e| (INVALID, e.to_string()))?;
            let mut result =
                match crate::aot::preview::render(&doc.path, &doc.text, options, &inputs) {
                    Ok(preview) => {
                        let mut result = json!(preview);
                        result["version"] = json!(doc.version);
                        result
                    }
                    Err(error) => json!({"version":doc.version,"error":error}),
                };
            result["dependencies"] = json!(inputs.paths());
            return Ok(result);
        }
        if method == "textDocument/inlayHint" && self.settings["enabled"] == false {
            return Ok(json!([]));
        }
        if method == "textDocument/completion" {
            let byte = doc
                .offset(&params["position"])
                .ok_or_else(|| (INVALID, "Expected completion position".into()))?;
            return Ok(completion::items(
                &self.workspace,
                doc,
                byte,
                &params["context"],
                &inputs,
            ));
        }
        let index = self
            .workspace
            .cache
            .index(doc.key, &doc.path, &doc.text, &inputs);
        let range = |i: usize| doc.range(&index.tokens[i].range);
        let location = |i: usize| json!({"uri":uri,"range":range(i)});
        let token = doc
            .offset(&params["position"])
            .and_then(|pos| index.token_at(pos));
        Ok(match method {
            "airr/previewOptions" => json!({"module":index.script!=Some(true)}),
            "textDocument/inlayHint" => {
                let start = doc.offset(&params["range"]["start"]).unwrap_or(0);
                let end = doc
                    .offset(&params["range"]["end"])
                    .unwrap_or(doc.text.len());
                let first = index.hints.partition_point(|h| h.at < start);
                let hints = index.hints[first..]
                    .iter()
                    .take_while(|h| h.at < end)
                    .filter(|h| {
                        let group = if h.parameter { "parameters" } else { "types" };
                        self.settings[group] != false
                    })
                    .map(|h| {
                        json!({
                            "position": doc.position(h.at), "label": h.label,
                            "kind": if h.parameter { 2 } else { 1 }
                        })
                    })
                    .collect::<Vec<_>>();
                json!(hints)
            }
            "textDocument/documentSymbol" => json!(
                index
                    .symbols
                    .iter()
                    .map(|s| doc.symbol(&index, s))
                    .collect::<Vec<_>>()
            ),
            "textDocument/semanticTokens/full" => doc.semantic_tokens(&index),
            "textDocument/foldingRange" => json!(
                index
                    .folds
                    .iter()
                    .map(|(start, end)| json!({"startLine":start,"endLine":end}))
                    .collect::<Vec<_>>()
            ),
            "textDocument/hover" => token
                .and_then(|i| {
                    index.hover_at(i).map(|info| {
                        json!({
                            "contents": { "kind": "plaintext", "value": info.trim() },
                            "range": range(i)
                        })
                    })
                })
                .unwrap_or_default(),
            "textDocument/definition" => token
                .and_then(|i| self.workspace.definition(doc, &index, i))
                .as_ref()
                .map(imported_location)
                .unwrap_or_default(),
            "textDocument/implementation" => {
                let hits = token
                    .map(|i| traits::implementations(&self.workspace, doc, &index, i))
                    .unwrap_or_default();
                Value::Array(hits.sites.iter().map(imported_location).collect())
            }
            "textDocument/prepareCallHierarchy" => {
                return self.prepare_hierarchy(doc, &index, token);
            }
            "textDocument/references" | "textDocument/documentHighlight" => {
                let highlights = method.ends_with("Highlight");
                if !highlights
                    && let Some(i) = token
                    && let Some(target) = crate::analysis::navigation::target(doc, &index, i)
                {
                    return self.function_references(
                        &target,
                        params["context"]["includeDeclaration"] == true,
                    );
                }
                if highlights && let Some(target) = token.and_then(|i| index.imported.get(&i)) {
                    let mut sites: Vec<_> = index
                        .imported
                        .iter()
                        .filter_map(|(&i, other)| (other == target).then_some(i))
                        .collect();
                    sites.sort_unstable();
                    return Ok(Value::Array(
                        sites
                            .into_iter()
                            .map(|i| json!({"range":range(i),"kind":2}))
                            .collect(),
                    ));
                }
                let ids = token
                    .map(|i| {
                        index.references(
                            i,
                            highlights || params["context"]["includeDeclaration"] == true,
                            highlights,
                        )
                    })
                    .unwrap_or_default();
                json!(
                    ids.into_iter()
                        .map(|i| if highlights {
                            json!({"range":range(i),"kind":if index.writes.contains(&i){3}else{2}})
                        } else {
                            location(i)
                        })
                        .collect::<Vec<_>>()
                )
            }
            _ => return Err((-32601, "Method not found".into())),
        })
    }
}

pub(crate) fn run(mode: crate::server::Mode) -> io::Result<ExitCode> {
    // Let a single large frame through an empty queue, never a backlog of
    // 32 full-sized documents. The reader can still cancel queued requests.
    const QUEUED_BYTES: usize = 8 * 1024 * 1024;
    let queued = Arc::new((Mutex::new(0usize), Condvar::new()));
    let producer = queued.clone();
    let revision = Arc::new(AtomicU64::default());
    let updates = revision.clone();
    let (tx, rx) = mpsc::sync_channel(32);
    // Keep cancellation state only for queued or in-flight requests. A late
    // notification must not cancel a later request that reuses the same id.
    let pending = Arc::new(Mutex::new(HashMap::<Value, bool>::new()));
    let reader = pending.clone();
    std::thread::spawn(move || {
        let mut input = io::stdin().lock();
        loop {
            let (msg, bytes) = match read(&mut input) {
                Ok(Some(msg)) => msg,
                Ok(None) => break,
                Err(err) => {
                    let _ = tx.send(Err(err));
                    break;
                }
            };
            if msg["method"] == "$/cancelRequest" {
                if let Some(flag) = reader.lock().unwrap().get_mut(&msg["params"]["id"]) {
                    *flag = true;
                }
                continue;
            }
            if let Some(id) = msg.get("id")
                && msg["method"].is_string()
            {
                reader.lock().unwrap().insert(id.clone(), false);
            }
            if matches!(
                msg["method"].as_str(),
                Some(
                    "textDocument/didOpen"
                        | "textDocument/didChange"
                        | "textDocument/didClose"
                        | "workspace/didChangeWatchedFiles"
                        | "workspace/didChangeWorkspaceFolders"
                )
            ) {
                updates.fetch_add(1, Ordering::Relaxed);
            }
            let generation = updates.load(Ordering::Relaxed);
            {
                let (size, ready) = &*producer;
                let mut pending = ready
                    .wait_while(size.lock().unwrap(), |count| {
                        *count > 0 && *count + bytes > QUEUED_BYTES
                    })
                    .unwrap();
                *pending += bytes;
            }
            if tx.send(Ok((msg, bytes, generation))).is_err() {
                break;
            }
        }
    });
    let mut server = Server::default();
    let mut remote = crate::server::Connection::open(mode);
    let mut out = io::stdout().lock();
    for message in rx {
        let (msg, bytes, generation) = message?;
        *queued.0.lock().unwrap() -= bytes;
        queued.1.notify_one();
        server.workspace.cache.configure(server.budget);
        let Some(method) = msg["method"].as_str() else {
            continue;
        };
        if method == "exit" {
            break;
        }
        let Some(id) = msg.get("id") else {
            server.notify(method, &msg["params"], &mut out)?;
            if let Some(peer) = &mut remote
                && !matches!(peer.editor(method, &msg["params"], true), Ok(Ok(_)))
            {
                remote = None;
            }
            continue;
        };
        let cancel = || Err((-32800, "Request cancelled".into()));
        let stale = || {
            (method.starts_with("textDocument/")
                || method.starts_with("airr/")
                || method.starts_with("callHierarchy/")
                || method == "workspace/symbol")
                && revision.load(Ordering::Relaxed) != generation
        };
        let modified = || Err((-32801, "Workspace changed".into()));
        let mut result = if pending.lock().unwrap().get(id) == Some(&true) {
            cancel()
        } else if stale() {
            modified()
        } else {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                // Mirror open buffers and lifecycle locally. If the service
                // disappears, the very same request can be answered in-process.
                if let Some(peer) = &mut remote {
                    match peer.editor(method, &msg["params"], false) {
                        Ok(reply) if !matches!(method, "initialize" | "shutdown") => return reply,
                        Err(_) => remote = None,
                        _ => {}
                    }
                }
                server.request(method, &msg["params"])
            }))
            .unwrap_or_else(|_| Err((-32603, "Analysis unavailable for this buffer".into())))
        };
        if pending.lock().unwrap().remove(id) == Some(true) {
            result = cancel();
        } else if stale() {
            result = modified();
        }
        let response = match result {
            Ok(value) => json!({"jsonrpc":"2.0","id":id,"result":value}),
            Err((code, message)) => {
                json!({"jsonrpc":"2.0","id":id,"error":{"code":code,"message":message}})
            }
        };
        send(&mut out, response)?;
    }
    Ok(if server.shutdown {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}
