# airr_web

Experimental AirR bindings for Web APIs shared by Bun and browsers. The package uses the host's built-in APIs and has no npm dependencies.

Add a local dependency in `AirR.toml`, adjusting the path to your checkout.

```toml
[dependencies]
airr_web = { path = "../airr_web" }
```

Read a response as text in `main.airr`.

```airr
use airr_web::{Request, fetch, response_text}

req := Request::get("data:text/plain,AirR")?
resp := fetch(req).await?
print(resp.status()?)
if resp.ok()? {
    print(response_text(resp).await?)
}
```

Run `airr run --backend=bun main.airr`. For a browser app, run `airr build --backend=browser main.airr --emit=ts -o gen/main.ts` and bundle the output as an ES module with top-level await. Keep the adapter source available to the bundler. For type checking, include the ES2022 and DOM libraries.

## Requests and responses

- `fetch(req)` starts when awaited. `req.send()?` starts immediately and returns a `std::js::JsPromise`. Use `wait_response(pending).await?` to read it more than once. Each wait refers to the same response.
- HTTP errors such as 404 return a response. Check `ok()?` or `status()?`. Network failures, cancellation and decoding errors propagate through `JsError`.
- `Request::text(url, "POST", body)?` sets a UTF-8 text content type. Use `req.headers()?.set(name, value)?` to override it before sending.
- Pass `controller.signal()?` to `fetch_with_signal` or `req.send_with_signal`. Call `controller.abort()?` to cancel.
- Read a body once with `response_text`, `response_json` or `response_bytes`. Call `resp.copy()?` before reading if you need a second consumer. JSON uses JavaScript numbers. Use decimal strings for integers that must remain exact.
- `url.search_params()?` is a live view. Changing it updates `url.href()?`. A missing query parameter or header yields `None`. An empty value yields `Some("")`.
- `encode_utf8` and `decode_utf8` use `JsUint8Array`. Decoding respects the view's offset and length, preserves a leading BOM and rejects invalid UTF-8.

See the [AirR API](src/lib.airr) and [TypeScript adapter](src/host.ts). The package keeps host handles private to AirR. Wrap them in a function returning ordinary data for a public TypeScript or npm API.
