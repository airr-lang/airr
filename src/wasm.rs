//! The JS boundary handles only strings. Diagnostic byte offsets refer to the
//! original UTF-8 source and script integers never pass through JS numbers.
use wasm_bindgen::prelude::wasm_bindgen;

// std::time::Instant panics on wasm32-unknown-unknown. Search budgets
// still need a monotonic clock inside the worker, including during Check.
#[wasm_bindgen]
extern "C" {
    #[wasm_bindgen(js_namespace = performance, js_name = now)]
    fn now_ms() -> f64;
}

pub(crate) struct SearchInstant(f64);

impl SearchInstant {
    pub(crate) fn now() -> Self {
        Self(now_ms())
    }

    pub(crate) fn elapsed(&self) -> std::time::Duration {
        std::time::Duration::from_secs_f64((now_ms() - self.0).max(0.0) / 1000.0)
    }
}

#[cfg(feature = "web-packages")]
#[wasm_bindgen]
pub fn load_airr_math(json: &str) -> bool {
    crate::modules::bundled::load_math(json)
}

#[cfg(feature = "web-packages")]
#[wasm_bindgen]
pub fn preview_cpp(source: &str) -> String {
    match crate::aot::cpp::browser(source) {
        Ok(report) => report.to_string(),
        Err(error) => serde_json::json!({
            "diagnostic": crate::report::record(&error, crate::frontend::ENTRY, Some(source)),
        }).to_string(),
    }
}

#[wasm_bindgen]
pub fn check(source: &str) -> String {
    serde_json::to_string(&crate::frontend::check(source)).expect("serializable diagnostic")
}

#[wasm_bindgen]
pub fn run(source: &str) -> String {
    serde_json::to_string(&crate::frontend::run(source)).expect("serializable script report")
}

#[wasm_bindgen]
pub fn preview(source: &str) -> String {
    serde_json::to_string(&crate::frontend::preview(source)).expect("serializable Rust preview")
}

#[cfg(feature = "ts")]
#[wasm_bindgen]
pub fn preview_ts(source: &str) -> String {
    let report = match crate::ts::browser(source) {
        Ok(module) => serde_json::json!({
            "typescript": module.source,
            "mappings": module.mappings,
            "diagnostic": null,
        }),
        Err(error) => serde_json::json!({
            "diagnostic": crate::report::record(&error, crate::frontend::ENTRY, Some(source)),
        }),
    };
    report.to_string()
}

#[wasm_bindgen]
pub fn test(source: &str) -> String {
    serde_json::to_string(&crate::frontend::test(source)).expect("serializable test report")
}
