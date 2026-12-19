//! The JS boundary handles only strings. Diagnostic byte offsets refer to the
//! original UTF-8 source and script integers never pass through JS numbers.
use wasm_bindgen::prelude::wasm_bindgen;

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

#[wasm_bindgen]
pub fn test(source: &str) -> String {
    serde_json::to_string(&crate::frontend::test(source)).expect("serializable test report")
}
