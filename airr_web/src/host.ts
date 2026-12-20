// AirR private handles cross this boundary as objects in the current realm.
function handle<T extends object>(type: new (...args: never[]) => T) {
  function guard(value: unknown): value is T {
    return value instanceof type
  }
  function read(value: unknown): T {
    if (!guard(value)) throw new TypeError("expected " + type.name)
    return value
  }
  return { guard, read }
}

const urls = handle(URL)
const params = handle(URLSearchParams)
const headers = handle(Headers)
const controllers = handle(AbortController)
const signals = handle(AbortSignal)
const requests = handle(Request)
const responses = handle(Response)

export const isUrl = urls.guard
export const isSearchParams = params.guard
export const isHeaders = headers.guard
export const isAbortController = controllers.guard
export const isAbortSignal = signals.guard
export const isRequest = requests.guard
export const isResponse = responses.guard

export const url_parse = (text: string) => new URL(text)
export const url_resolve = (base: object, relative: string) => new URL(relative, urls.read(base))
export const url_href = (url: object) => urls.read(url).href
export const url_origin = (url: object) => urls.read(url).origin
export const url_pathname = (url: object) => urls.read(url).pathname
export const url_params = (url: object) => urls.read(url).searchParams

export const params_parse = (text: string) => new URLSearchParams(text)
export const params_get = (p: object, name: string) => params.read(p).get(name) ?? undefined
export const params_get_all = (p: object, name: string) => params.read(p).getAll(name)
export const params_has = (p: object, name: string) => params.read(p).has(name)
export const params_encode = (p: object) => params.read(p).toString()

export function params_append(p: object, name: string, value: string) {
  params.read(p).append(name, value)
  return null
}

export function params_set(p: object, name: string, value: string) {
  params.read(p).set(name, value)
  return null
}

export function params_delete(p: object, name: string) {
  params.read(p).delete(name)
  return null
}

export const headers_new = () => new Headers()
export const headers_get = (h: object, name: string) => headers.read(h).get(name) ?? undefined
export const headers_has = (h: object, name: string) => headers.read(h).has(name)

export function headers_append(h: object, name: string, value: string) {
  headers.read(h).append(name, value)
  return null
}

export function headers_set(h: object, name: string, value: string) {
  headers.read(h).set(name, value)
  return null
}

export function headers_delete(h: object, name: string) {
  headers.read(h).delete(name)
  return null
}

export const controller_new = () => new AbortController()
export const controller_signal = (c: object) => controllers.read(c).signal
export const signal_aborted = (s: object) => signals.read(s).aborted

export function controller_abort(c: object) {
  controllers.read(c).abort()
  return null
}

export const request_get = (url: string) => new Request(url)
export const request_text = (url: string, method: string, body: string) =>
  new Request(url, { method, body, headers: { "Content-Type": "text/plain;charset=UTF-8" } })
export const request_headers = (r: object) => requests.read(r).headers
export const request_send = (r: object) => fetch(requests.read(r))
export function request_send_with_signal(r: object, s: object): Promise<Response> {
  const signal = signals.read(s)
  // Bun can fulfill data: URLs even when the signal was already aborted.
  if (signal.aborted) return Promise.reject(signal.reason)
  return fetch(requests.read(r), { signal })
}

export const as_response = responses.read
export const response_status = (r: object) => BigInt(responses.read(r).status)
export const response_ok = (r: object) => responses.read(r).ok
export const response_url = (r: object) => responses.read(r).url
export const response_headers = (r: object) => responses.read(r).headers
export const response_body_used = (r: object) => responses.read(r).bodyUsed
export const response_copy = (r: object) => responses.read(r).clone()
export const response_text = (r: object) => responses.read(r).text()
export const response_json = (r: object): Promise<unknown> => responses.read(r).json()
export const response_bytes = async (r: object) => new Uint8Array(await responses.read(r).arrayBuffer())

export const encode_utf8 = (text: string) => new TextEncoder().encode(text)
export const decode_utf8 = (bytes: Uint8Array) =>
  new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes)
